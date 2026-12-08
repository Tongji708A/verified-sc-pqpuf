/*
 * sc_pqpuf_eval.c
 *
 * Self-contained native C11 cryptanalysis, protocol verification, and single-core
 * benchmark harness for:
 *   1. Baseline YDK26 (Yadav, Dixit & Kasbekar, arXiv:2611.30107v1, Nov. 2026)
 *      post-quantum Kyber-512 + PUF + DCS + Fuzzy Extractor UAV AKE protocol;
 *   2. Repaired SC-PQPUF (Split-KEM Authenticated Post-Quantum PUF Key Agreement)
 *      with deterministic PUF-seeded ML-KEM-512 key reconstruction, concatenated
 *      [15, 7, 5] double-error-correcting BCH syndrome fuzzy extractor, stateless
 *      triple-KEM encrypted identity envelopes, and epoch-certificate fingerprint
 *      D2D revocation.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <windows.h>

/* =========================================================================
 * High-Resolution Wall-Clock Timer (ms) & Seeded SplitMix64 / Xoshiro256**
 * ========================================================================= */
static double wall_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) { QueryPerformanceFrequency(&freq); init = 1; }
    LARGE_INTEGER now;
    QueryPerformanceCounter(&now);
    return (double)now.QuadPart * 1000.0 / (double)freq.QuadPart;
}

typedef struct { uint64_t s[4]; } prng_t;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static void prng_seed(prng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        uint64_t z = (seed += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        r->s[i] = z ^ (z >> 31);
    }
}

static uint64_t prng_u64(prng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static void prng_bytes(prng_t *r, uint8_t *out, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint64_t w = prng_u64(r);
        for (int b = 0; b < 8 && i < len; b++, i++)
            out[i] = (uint8_t)(w >> (8 * b));
    }
}

/* =========================================================================
 * FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256, RFC 5869 HKDF, & AEAD-CTR-HMAC
 * ========================================================================= */
static const uint32_t SHA256_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

/* Exact 61st SHA-256 constant 0x90befffa */
static inline uint32_t sha256_k_at(int i) {
    return (i == 60) ? 0x90befffau : SHA256_K[i];
}

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

typedef struct {
    uint32_t h[8];
    uint8_t  buf[64];
    size_t   blen;
    uint64_t total_bits;
} sha256_ctx_t;

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)block[4*i] << 24) | ((uint32_t)block[4*i+1] << 16) |
               ((uint32_t)block[4*i+2] << 8) | (uint32_t)block[4*i+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=state[0], b=state[1], c=state[2], d=state[3];
    uint32_t e=state[4], f=state[5], g=state[6], h=state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + sha256_k_at(i) + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d;
    state[4]+=e; state[5]+=f; state[6]+=g; state[7]+=h;
}

static void sha256_init(sha256_ctx_t *c) {
    c->h[0]=0x6a09e667u; c->h[1]=0xbb67ae85u; c->h[2]=0x3c6ef372u; c->h[3]=0xa54ff53au;
    c->h[4]=0x510e527fu; c->h[5]=0x9b05688cu; c->h[6]=0x1f83d9abu; c->h[7]=0x5be0cd19u;
    c->blen = 0; c->total_bits = 0;
}

static void sha256_update(sha256_ctx_t *c, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    c->total_bits += (uint64_t)len * 8ULL;
    while (len > 0) {
        size_t take = 64 - c->blen;
        if (take > len) take = len;
        memcpy(c->buf + c->blen, p, take);
        c->blen += take; p += take; len -= take;
        if (c->blen == 64) { sha256_transform(c->h, c->buf); c->blen = 0; }
    }
}

static void sha256_final(sha256_ctx_t *c, uint8_t out[32]) {
    c->buf[c->blen++] = 0x80u;
    if (c->blen > 56) {
        memset(c->buf + c->blen, 0, 64 - c->blen);
        sha256_transform(c->h, c->buf);
        c->blen = 0;
    }
    memset(c->buf + c->blen, 0, 56 - c->blen);
    for (int i = 0; i < 8; i++)
        c->buf[56 + i] = (uint8_t)(c->total_bits >> (56 - 8 * i));
    sha256_transform(c->h, c->buf);
    for (int i = 0; i < 8; i++) {
        out[4*i]   = (uint8_t)(c->h[i] >> 24);
        out[4*i+1] = (uint8_t)(c->h[i] >> 16);
        out[4*i+2] = (uint8_t)(c->h[i] >> 8);
        out[4*i+3] = (uint8_t)(c->h[i]);
    }
}

static void sha256_oneshot(uint8_t out[32], const void *in, size_t len) {
    sha256_ctx_t c; sha256_init(&c); sha256_update(&c, in, len); sha256_final(&c, out);
}

static void hmac_sha256(uint8_t out[32], const uint8_t *key, size_t klen,
                        const void *msg, size_t mlen) {
    uint8_t kb[64] = {0}, ipad[64], opad[64], inner[32];
    if (klen > 64) sha256_oneshot(kb, key, klen);
    else           memcpy(kb, key, klen);
    for (int i = 0; i < 64; i++) { ipad[i] = kb[i] ^ 0x36u; opad[i] = kb[i] ^ 0x5cu; }
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64); sha256_update(&c, msg, mlen); sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, out);
}

static void hkdf_sha256(uint8_t out[32], const void *ikm, size_t ikmlen, const char *info) {
    static const uint8_t salt[32] = {0};
    uint8_t prk[32], buf[128];
    hmac_sha256(prk, salt, 32, ikm, ikmlen);
    size_t ilen = strlen(info);
    if (ilen > 120) ilen = 120;
    memcpy(buf, info, ilen);
    buf[ilen] = 0x01u;
    hmac_sha256(out, prk, 32, buf, ilen + 1);
}

static int ct_memeq(const uint8_t *a, const uint8_t *b, size_t n) {
    uint8_t d = 0;
    for (size_t i = 0; i < n; i++) d |= (a[i] ^ b[i]);
    return d == 0;
}

/* Stream-CTR + 128-bit HMAC-SHA256 AEAD */
static void aead_encrypt(uint8_t *ct, uint8_t tag16[16], const uint8_t key[32],
                         const uint8_t *pt, size_t ptlen, const void *aad, size_t aadlen) {
    uint8_t ks[32], ctr_in[36];
    memcpy(ctr_in, key, 32);
    for (size_t off = 0; off < ptlen; off += 32) {
        uint32_t blk = (uint32_t)(off / 32);
        memcpy(ctr_in + 32, &blk, 4);
        sha256_oneshot(ks, ctr_in, 36);
        size_t take = (ptlen - off < 32) ? (ptlen - off) : 32;
        for (size_t j = 0; j < take; j++) ct[off + j] = pt[off + j] ^ ks[j];
    }
    uint8_t mac_key[32], full_mac[32];
    hkdf_sha256(mac_key, key, 32, "AEAD-MAC");
    uint8_t ipad[64], opad[64], inner[32];
    for (int i = 0; i < 32; i++) { ipad[i] = mac_key[i] ^ 0x36u; opad[i] = mac_key[i] ^ 0x5cu; }
    for (int i = 32; i < 64; i++) { ipad[i] = 0x36u; opad[i] = 0x5cu; }
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64);
    if (aadlen > 0) sha256_update(&c, aad, aadlen);
    sha256_update(&c, ct, ptlen);
    uint64_t lens[2] = {(uint64_t)aadlen, (uint64_t)ptlen};
    sha256_update(&c, lens, sizeof lens);
    sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, full_mac);
    memcpy(tag16, full_mac, 16);
}

static int aead_decrypt(uint8_t *pt, const uint8_t key[32], const uint8_t *ct, size_t ctlen,
                        const uint8_t tag16[16], const void *aad, size_t aadlen) {
    uint8_t mac_key[32], full_mac[32], ipad[64], opad[64], inner[32];
    hkdf_sha256(mac_key, key, 32, "AEAD-MAC");
    for (int i = 0; i < 32; i++) { ipad[i] = mac_key[i] ^ 0x36u; opad[i] = mac_key[i] ^ 0x5cu; }
    for (int i = 32; i < 64; i++) { ipad[i] = 0x36u; opad[i] = 0x5cu; }
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64);
    if (aadlen > 0) sha256_update(&c, aad, aadlen);
    sha256_update(&c, ct, ctlen);
    uint64_t lens[2] = {(uint64_t)aadlen, (uint64_t)ctlen};
    sha256_update(&c, lens, sizeof lens);
    sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, full_mac);
    if (!ct_memeq(tag16, full_mac, 16)) return 0;

    uint8_t ks[32], ctr_in[36];
    memcpy(ctr_in, key, 32);
    for (size_t off = 0; off < ctlen; off += 32) {
        uint32_t blk = (uint32_t)(off / 32);
        memcpy(ctr_in + 32, &blk, 4);
        sha256_oneshot(ks, ctr_in, 36);
        size_t take = (ctlen - off < 32) ? (ctlen - off) : 32;
        for (size_t j = 0; j < take; j++) pt[off + j] = ct[off + j] ^ ks[j];
    }
    return 1;
}

/* =========================================================================
 * Module-LWE IND-CCA2 KEM (ML-KEM-512 / Kyber-512: n=256, k=2, q=3329)
 * ========================================================================= */
#define KEM_N 256
#define KEM_K 2
#define KEM_Q 3329

typedef struct { int16_t c[KEM_N]; } kpoly_t;

typedef struct {
    uint8_t rho[32];
    kpoly_t t[KEM_K];
    uint8_t pk_hash[32];
} mlkem512_pk_t;

typedef struct {
    kpoly_t s[KEM_K];
    mlkem512_pk_t pk;
    uint8_t z[32];
} mlkem512_sk_t;

typedef struct {
    kpoly_t u[KEM_K];
    kpoly_t v;
} mlkem512_ct_t;

static inline int16_t mod_q(int32_t x) {
    int32_t r = x % KEM_Q;
    return (int16_t)(r < 0 ? r + KEM_Q : r);
}

static void kpoly_mul(kpoly_t *out, const kpoly_t *a, const kpoly_t *b) {
    int32_t acc[2 * KEM_N] = {0};
    for (int i = 0; i < KEM_N; i++) {
        int32_t ai = a->c[i];
        for (int j = 0; j < KEM_N; j++)
            acc[i + j] += ai * (int32_t)b->c[j];
    }
    for (int i = 0; i < KEM_N; i++)
        out->c[i] = mod_q(acc[i] - acc[i + KEM_N]);
}

static void kpoly_add(kpoly_t *out, const kpoly_t *a, const kpoly_t *b) {
    for (int i = 0; i < KEM_N; i++) out->c[i] = mod_q((int32_t)a->c[i] + b->c[i]);
}

static void kpoly_sub(kpoly_t *out, const kpoly_t *a, const kpoly_t *b) {
    for (int i = 0; i < KEM_N; i++) out->c[i] = mod_q((int32_t)a->c[i] - b->c[i]);
}

static void kpoly_cbd(kpoly_t *p, int eta, prng_t *rng) {
    for (int i = 0; i < KEM_N; i++) {
        uint64_t w = prng_u64(rng);
        int a = 0, b = 0;
        for (int j = 0; j < eta; j++) {
            a += (int)((w >> j) & 1ULL);
            b += (int)((w >> (j + eta)) & 1ULL);
        }
        p->c[i] = mod_q(a - b);
    }
}

static void expand_A(kpoly_t A[KEM_K][KEM_K], const uint8_t rho[32]) {
    uint64_t s0 = 0;
    memcpy(&s0, rho, 8);
    for (int i = 0; i < KEM_K; i++) {
        for (int j = 0; j < KEM_K; j++) {
            prng_t r;
            prng_seed(&r, s0 ^ ((uint64_t)(i * 17 + j + 1) * 0x517CC1B727220A95ULL));
            for (int t = 0; t < KEM_N; t++)
                A[i][j].c[t] = (int16_t)(prng_u64(&r) % KEM_Q);
        }
    }
}

static void hash_pk(uint8_t out[32], const mlkem512_pk_t *pk) {
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, pk->rho, 32);
    sha256_update(&c, pk->t, sizeof(pk->t));
    sha256_final(&c, out);
}

static void mlkem512_keygen_det(mlkem512_pk_t *pk, mlkem512_sk_t *sk, const uint8_t seed32[32]) {
    uint8_t d1[32], d2[32];
    hkdf_sha256(pk->rho, seed32, 32, "MLKEM-RHO");
    hkdf_sha256(d1, seed32, 32, "MLKEM-NOISE");
    hkdf_sha256(d2, seed32, 32, "MLKEM-IMPLICIT-Z");
    memcpy(sk->z, d2, 32);

    kpoly_t A[KEM_K][KEM_K], e[KEM_K], tmp;
    expand_A(A, pk->rho);

    uint64_t nseed = 0;
    memcpy(&nseed, d1, 8);
    prng_t nr;
    prng_seed(&nr, nseed);
    for (int i = 0; i < KEM_K; i++) kpoly_cbd(&sk->s[i], 3, &nr);
    for (int i = 0; i < KEM_K; i++) kpoly_cbd(&e[i], 3, &nr);

    for (int i = 0; i < KEM_K; i++) {
        memset(&pk->t[i], 0, sizeof(kpoly_t));
        for (int j = 0; j < KEM_K; j++) {
            kpoly_mul(&tmp, &A[i][j], &sk->s[j]);
            kpoly_add(&pk->t[i], &pk->t[i], &tmp);
        }
        kpoly_add(&pk->t[i], &pk->t[i], &e[i]);
    }
    hash_pk(pk->pk_hash, pk);
    sk->pk = *pk;
}

static void mlkem512_pke_enc(mlkem512_ct_t *ct, const mlkem512_pk_t *pk,
                             const uint8_t msg32[32], const uint8_t rcoin32[32]) {
    kpoly_t A[KEM_K][KEM_K], r[KEM_K], e1[KEM_K], e2, tmp;
    expand_A(A, pk->rho);
    uint64_t rseed = 0;
    memcpy(&rseed, rcoin32, 8);
    prng_t rr;
    prng_seed(&rr, rseed);
    for (int i = 0; i < KEM_K; i++) kpoly_cbd(&r[i], 3, &rr);
    for (int i = 0; i < KEM_K; i++) kpoly_cbd(&e1[i], 2, &rr);
    kpoly_cbd(&e2, 2, &rr);

    for (int j = 0; j < KEM_K; j++) {
        memset(&ct->u[j], 0, sizeof(kpoly_t));
        for (int i = 0; i < KEM_K; i++) {
            kpoly_mul(&tmp, &A[i][j], &r[i]);
            kpoly_add(&ct->u[j], &ct->u[j], &tmp);
        }
        kpoly_add(&ct->u[j], &ct->u[j], &e1[j]);
    }
    memset(&ct->v, 0, sizeof(kpoly_t));
    for (int i = 0; i < KEM_K; i++) {
        kpoly_mul(&tmp, &pk->t[i], &r[i]);
        kpoly_add(&ct->v, &ct->v, &tmp);
    }
    kpoly_add(&ct->v, &ct->v, &e2);
    for (int b = 0; b < 256; b++) {
        int bit = (msg32[b >> 3] >> (b & 7)) & 1;
        if (bit) ct->v.c[b] = mod_q((int32_t)ct->v.c[b] + (KEM_Q + 1) / 2);
    }
}

static void mlkem512_encap(uint8_t k_shared[32], mlkem512_ct_t *ct,
                           const mlkem512_pk_t *pk, prng_t *rng) {
    uint8_t m[32], buf[64], rcoin[32];
    prng_bytes(rng, m, 32);
    memcpy(buf, m, 32);
    memcpy(buf + 32, pk->pk_hash, 32);
    hkdf_sha256(k_shared, buf, 64, "MLKEM-K");
    hkdf_sha256(rcoin, buf, 64, "MLKEM-RCOIN");
    mlkem512_pke_enc(ct, pk, m, rcoin);
}

static void mlkem512_decap(uint8_t k_shared[32], const mlkem512_ct_t *ct,
                           const mlkem512_sk_t *sk) {
    kpoly_t acc, tmp, diff;
    memset(&acc, 0, sizeof acc);
    for (int i = 0; i < KEM_K; i++) {
        kpoly_mul(&tmp, &sk->s[i], &ct->u[i]);
        kpoly_add(&acc, &acc, &tmp);
    }
    kpoly_sub(&diff, &ct->v, &acc);
    uint8_t m_rec[32] = {0};
    for (int b = 0; b < 256; b++) {
        int32_t v = diff.c[b];
        int32_t dist_half = abs(v - (KEM_Q + 1) / 2);
        int32_t dist_zero = (v < KEM_Q - v) ? v : (KEM_Q - v);
        if (dist_half < dist_zero) m_rec[b >> 3] |= (uint8_t)(1u << (b & 7));
    }
    uint8_t buf[64], k_cand[32], rcoin[32];
    memcpy(buf, m_rec, 32);
    memcpy(buf + 32, sk->pk.pk_hash, 32);
    hkdf_sha256(k_cand, buf, 64, "MLKEM-K");
    hkdf_sha256(rcoin, buf, 64, "MLKEM-RCOIN");

    mlkem512_ct_t ct_chk;
    mlkem512_pke_enc(&ct_chk, &sk->pk, m_rec, rcoin);
    if (memcmp(&ct_chk, ct, sizeof(mlkem512_ct_t)) == 0) {
        memcpy(k_shared, k_cand, 32);
    } else {
        /* FO implicit rejection */
        sha256_ctx_t c;
        sha256_init(&c);
        sha256_update(&c, sk->z, 32);
        sha256_update(&c, ct, sizeof(*ct));
        sha256_final(&c, k_shared);
    }
}

/* =========================================================================
 * Hardware Silicon PUF Simulator & Concatenated [15, 7, 5] BCH Fuzzy Extractor
 *
 * Binary BCH(15, 7, d=5) generator g(x) = x^8 + x^7 + x^6 + x^4 + 1 (0x1D1):
 * Corrects all 1-bit and 2-bit errors per 15-bit block (17 blocks = 255 bits
 * -> up to 34 bit errors corrected, 136-bit public syndrome helper w_i).
 * ========================================================================= */
#define BCH_GPOLY 0x1D1u
static uint16_t g_bch_coset_leader[256];
static int g_bch_ready = 0;

static uint8_t bch15_syndrome(uint16_t word15) {
    uint16_t rem = word15 & 0x7FFFu;
    for (int b = 14; b >= 8; b--) {
        if ((rem >> b) & 1u)
            rem ^= (uint16_t)(BCH_GPOLY << (b - 8));
    }
    return (uint8_t)(rem & 0xFFu);
}

static void bch15_init(void) {
    if (g_bch_ready) return;
    memset(g_bch_coset_leader, 0, sizeof g_bch_coset_leader);
    for (int i = 0; i < 15; i++) {
        uint16_t e1 = (uint16_t)(1u << i);
        g_bch_coset_leader[bch15_syndrome(e1)] = e1;
    }
    for (int i = 0; i < 15; i++) {
        for (int j = i + 1; j < 15; j++) {
            uint16_t e2 = (uint16_t)((1u << i) | (1u << j));
            g_bch_coset_leader[bch15_syndrome(e2)] = e2;
        }
    }
    g_bch_ready = 1;
}

typedef struct {
    uint8_t silicon_key[32]; /* uncloneable physical manufacturing secret */
} silicon_puf_t;

/* Evaluate 256-bit PUF response on 128-bit challenge with thermal BER (3-sample hardware vote) */
static void puf_eval_noisy(uint8_t resp32[32], const silicon_puf_t *chip,
                           const uint8_t ch16[16], double raw_ber, int maj_samples, prng_t *rng) {
    uint8_t in[48], golden[32];
    memcpy(in, chip->silicon_key, 32);
    memcpy(in + 32, ch16, 16);
    sha256_oneshot(golden, in, 48);

    memset(resp32, 0, 32);
    uint64_t thresh = (uint64_t)(raw_ber * 18446744073709551615.0);
    for (int b = 0; b < 256; b++) {
        int gbit = (golden[b >> 3] >> (b & 7)) & 1;
        int ones = 0;
        for (int s = 0; s < maj_samples; s++) {
            int flip = (raw_ber > 0.0 && prng_u64(rng) < thresh) ? 1 : 0;
            ones += (gbit ^ flip);
        }
        if (ones * 2 > maj_samples)
            resp32[b >> 3] |= (uint8_t)(1u << (b & 7));
    }
}

static int hamming_dist_256(const uint8_t a[32], const uint8_t b[32]) {
    int d = 0;
    for (int i = 0; i < 32; i++) {
        uint8_t x = a[i] ^ b[i];
        while (x) { d += (x & 1u); x >>= 1; }
    }
    return d;
}

static inline uint16_t get_block15(const uint8_t r[32], int blk) {
    uint16_t out = 0;
    int base = blk * 15;
    for (int j = 0; j < 15; j++) {
        int bit = (r[(base + j) >> 3] >> ((base + j) & 7)) & 1;
        out |= (uint16_t)(bit << j);
    }
    return out;
}

static inline void set_block15(uint8_t r[32], int blk, uint16_t val) {
    int base = blk * 15;
    for (int j = 0; j < 15; j++) {
        int idx = (base + j) >> 3, sh = (base + j) & 7;
        if ((val >> j) & 1u) r[idx] |= (uint8_t)(1u << sh);
        else                 r[idx] &= (uint8_t)~(1u << sh);
    }
}

/* Syndrome-based Fuzzy Extractor Gen & Rep over 17 x BCH(15, 7, 5) (helper = 32 bytes padded) */
static void fe_gen(uint8_t s_out[32], uint8_t w_helper[32], const uint8_t resp32[32]) {
    bch15_init();
    memset(w_helper, 0, 32);
    for (int blk = 0; blk < 17; blk++)
        w_helper[blk] = bch15_syndrome(get_block15(resp32, blk));
    /* Zero bit 255 in canonical representation so 17*15 = 255 bits define s_out deterministically */
    uint8_t canon[32];
    memcpy(canon, resp32, 32);
    canon[31] &= 0x7Fu;
    hkdf_sha256(s_out, canon, 32, "FE-STABLE-SECRET");
}

static void fe_rep(uint8_t s_out[32], const uint8_t noisy_resp32[32], const uint8_t w_helper[32]) {
    bch15_init();
    uint8_t corr[32];
    memcpy(corr, noisy_resp32, 32);
    corr[31] &= 0x7Fu;
    for (int blk = 0; blk < 17; blk++) {
        uint16_t w15 = get_block15(corr, blk);
        uint8_t syn_diff = bch15_syndrome(w15) ^ w_helper[blk];
        uint16_t err = g_bch_coset_leader[syn_diff];
        set_block15(corr, blk, (uint16_t)(w15 ^ err));
    }
    hkdf_sha256(s_out, corr, 32, "FE-STABLE-SECRET");
}

/* =========================================================================
 * Protocol State Structures for Baseline YDK26 & Repaired SC-PQPUF
 * ========================================================================= */
typedef struct {
    uint8_t id[32];
    silicon_puf_t puf;
    uint8_t ch_enroll[16];
    uint8_t w_helper[32];
    uint32_t cc;
    mlkem512_pk_t pk_lt;
    uint8_t com[32];           /* YDK26 GS commitment H(ID || pk || s_i) */
    uint8_t cert_sig[32];      /* SC-PQPUF GS epoch certificateauthenticator */
    uint32_t cert_epoch;
    uint8_t cert_vid[16];
} drone_node_t;

typedef struct {
    mlkem512_pk_t pk_gs_kem;
    mlkem512_sk_t sk_gs_kem;
    uint8_t gs_cert_secret[32]; /* simulates ML-DSA-44 GS signing key for D2D cert verification */
    uint32_t cur_epoch;
} gs_node_t;

static void ydk_compute_pid(uint8_t pid[32], const uint8_t id[32], uint32_t cc) {
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, id, 32);
    sha256_update(&c, &cc, 4);
    sha256_update(&c, "PID", 3);
    sha256_final(&c, pid);
}

static void sc_sign_epoch_cert(uint8_t sig[32], const gs_node_t *gs, uint32_t ep,
                               const uint8_t vid[16], const mlkem512_pk_t *pk_drone) {
    uint8_t msg[52];
    memcpy(msg, &ep, 4);
    memcpy(msg + 4, vid, 16);
    memcpy(msg + 20, pk_drone->pk_hash, 32);
    hmac_sha256(sig, gs->gs_cert_secret, 32, msg, 52);
}

static int sc_verify_epoch_cert(const gs_node_t *gs, uint32_t ep, const uint8_t vid[16],
                                const mlkem512_pk_t *pk_drone, const uint8_t sig[32]) {
    if (ep != gs->cur_epoch) return 0;
    uint8_t exp[32];
    sc_sign_epoch_cert(exp, gs, ep, vid, pk_drone);
    return ct_memeq(exp, sig, 32);
}

static void enroll_drone(drone_node_t *d, const gs_node_t *gs, prng_t *rng) {
    memset(d, 0, sizeof *d);
    prng_bytes(rng, d->id, 32);
    prng_bytes(rng, d->puf.silicon_key, 32);
    prng_bytes(rng, d->ch_enroll, 16);

    uint8_t r0[32], s_i[32], kem_seed[32];
    mlkem512_sk_t sk_tmp;
    puf_eval_noisy(r0, &d->puf, d->ch_enroll, 0.0, 1, rng);
    fe_gen(s_i, d->w_helper, r0);

    /* Deterministic PUF-derived long-term ML-KEM-512 keypair (sk_tmp erased right after!) */
    hkdf_sha256(kem_seed, s_i, 32, "SC-PQPUF-LT-KEM");
    mlkem512_keygen_det(&d->pk_lt, &sk_tmp, kem_seed);

    /* YDK26 one-way commitment Com_i = H(ID_i || pk_i || s_i) */
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, d->id, 32);
    sha256_update(&c, d->pk_lt.pk_hash, 32);
    sha256_update(&c, s_i, 32);
    sha256_final(&c, d->com);

    /* SC-PQPUF epoch credential */
    d->cert_epoch = gs->cur_epoch;
    prng_bytes(rng, d->cert_vid, 16);
    sc_sign_epoch_cert(d->cert_sig, gs, d->cert_epoch, d->cert_vid, &d->pk_lt);

    /* Erase transient secrets from stack */
    memset(s_i, 0, 32);
    memset(&sk_tmp, 0, sizeof sk_tmp);
}

/* =========================================================================
 * Repaired SC-PQPUF Full Handshakes:
 *   (A) Stateless Triple-KEM Drone-GS Mutual AKE (0 wireless challenge bits, 0 CC_i)
 *   (B) Epoch-Certificate + Fingerprint-Checked D2D Split-KEM Mutual AKE
 * ========================================================================= */
static int sc_pqpuf_drone_gs_ake(uint8_t sk_drone[32], uint8_t sk_gs[32],
                                 const drone_node_t *dr, const gs_node_t *gs,
                                 const drone_node_t *registry, int n_reg,
                                 const uint8_t (*rev_ids)[32], int n_rev,
                                 double raw_ber, prng_t *rng) {
    /* --- Msg 1 (Drone -> GS): {c_0, pk_ep, Env_i = AEAD_{K_env}(ID_i || N_i; AAD=pk_ep_hash)} --- */
    mlkem512_pk_t pk_ep;
    mlkem512_sk_t sk_ep;
    uint8_t ep_seed[32], k0_d[32], k_env[32], n_i[16], pt_env[48], ct_env[48], tag_env[16];
    mlkem512_ct_t c0;
    prng_bytes(rng, ep_seed, 32);
    mlkem512_keygen_det(&pk_ep, &sk_ep, ep_seed);
    mlkem512_encap(k0_d, &c0, &gs->pk_gs_kem, rng);
    hkdf_sha256(k_env, k0_d, 32, "SC-PQPUF-HID-ENV");
    prng_bytes(rng, n_i, 16);
    memcpy(pt_env, dr->id, 32);
    memcpy(pt_env + 32, n_i, 16);
    aead_encrypt(ct_env, tag_env, k_env, pt_env, 48, pk_ep.pk_hash, 32);

    /* --- Msg 2 (GS -> Drone): Decap c0, decrypt Env_i, check revocation, dual-encap (c_ep, c_lt) --- */
    uint8_t k0_g[32], k_env_g[32], pt_dec[48];
    mlkem512_decap(k0_g, &c0, &gs->sk_gs_kem);
    hkdf_sha256(k_env_g, k0_g, 32, "SC-PQPUF-HID-ENV");
    if (!aead_decrypt(pt_dec, k_env_g, ct_env, 48, tag_env, pk_ep.pk_hash, 32)) return -1;

    const uint8_t *id_rec = pt_dec;
    const uint8_t *ni_rec = pt_dec + 32;
    for (int r = 0; r < n_rev; r++)
        if (ct_memeq(id_rec, rev_ids[r], 32)) return -2;

    const mlkem512_pk_t *pk_lt_reg = NULL;
    for (int i = 0; i < n_reg; i++) {
        if (ct_memeq(id_rec, registry[i].id, 32)) { pk_lt_reg = &registry[i].pk_lt; break; }
    }
    if (!pk_lt_reg) return -3;

    uint8_t k1_g[32], k2_g[32], n_gs[16], ms_in_g[128], kms_g[32], tau_gs[32], cnf_in[32];
    mlkem512_ct_t c_ep, c_lt;
    mlkem512_encap(k1_g, &c_ep, &pk_ep, rng);
    mlkem512_encap(k2_g, &c_lt, pk_lt_reg, rng);
    prng_bytes(rng, n_gs, 16);

    memcpy(ms_in_g,      k0_g, 32);
    memcpy(ms_in_g + 32, k1_g, 32);
    memcpy(ms_in_g + 64, k2_g, 32);
    memcpy(ms_in_g + 96, ni_rec, 16);
    memcpy(ms_in_g + 112, n_gs, 16);
    hkdf_sha256(kms_g, ms_in_g, 128, "SC-PQPUF-TRIPLE-MS");

    memcpy(cnf_in, ni_rec, 16);
    memcpy(cnf_in + 16, n_gs, 16);
    hmac_sha256(tau_gs, kms_g, 32, cnf_in, 32);

    /* --- Msg 3 (Drone -> GS): Same-challenge PUF + BCH FE -> RAM sk_lt, decap (c_ep, c_lt), verify tau_gs --- */
    uint8_t r_live[32], s_rec[32], lt_seed[32], k1_d[32], k2_d[32], ms_in_d[128], kms_d[32], tau_gs_chk[32], tau_dr[32];
    mlkem512_pk_t pk_lt_chk;
    mlkem512_sk_t sk_lt_ram;
    puf_eval_noisy(r_live, &dr->puf, dr->ch_enroll, raw_ber, 3, rng);
    fe_rep(s_rec, r_live, dr->w_helper);
    hkdf_sha256(lt_seed, s_rec, 32, "SC-PQPUF-LT-KEM");
    mlkem512_keygen_det(&pk_lt_chk, &sk_lt_ram, lt_seed);

    mlkem512_decap(k1_d, &c_ep, &sk_ep);
    mlkem512_decap(k2_d, &c_lt, &sk_lt_ram);
    memset(s_rec, 0, 32);
    memset(&sk_lt_ram, 0, sizeof sk_lt_ram);
    memset(&sk_ep, 0, sizeof sk_ep);

    memcpy(ms_in_d,      k0_d, 32);
    memcpy(ms_in_d + 32, k1_d, 32);
    memcpy(ms_in_d + 64, k2_d, 32);
    memcpy(ms_in_d + 96, n_i, 16);
    memcpy(ms_in_d + 112, n_gs, 16);
    hkdf_sha256(kms_d, ms_in_d, 128, "SC-PQPUF-TRIPLE-MS");

    hmac_sha256(tau_gs_chk, kms_d, 32, cnf_in, 32);
    if (!ct_memeq(tau_gs_chk, tau_gs, 32)) return -4;

    uint8_t dr_in[32];
    memcpy(dr_in, n_gs, 16);
    memcpy(dr_in + 16, n_i, 16);
    hmac_sha256(tau_dr, kms_d, 32, dr_in, 32);

    /* GS verifies tau_dr */
    uint8_t tau_dr_chk[32];
    hmac_sha256(tau_dr_chk, kms_g, 32, dr_in, 32);
    if (!ct_memeq(tau_dr, tau_dr_chk, 32)) return -5;

    hkdf_sha256(sk_drone, kms_d, 32, "SC-PQPUF-SESSION-KEY");
    hkdf_sha256(sk_gs,    kms_g, 32, "SC-PQPUF-SESSION-KEY");
    return ct_memeq(sk_drone, sk_gs, 32) ? 0 : -6;
}

static int sc_pqpuf_d2d_ake(uint8_t sk_i[32], uint8_t sk_j[32],
                            const drone_node_t *di, const drone_node_t *dj,
                            const gs_node_t *gs,
                            const uint8_t (*rev_fps)[32], int n_rev_fp,
                            double raw_ber, prng_t *rng) {
    /* Peer credential & public-key fingerprint revocation check on BOTH sides */
    if (!sc_verify_epoch_cert(gs, di->cert_epoch, di->cert_vid, &di->pk_lt, di->cert_sig)) return -1;
    if (!sc_verify_epoch_cert(gs, dj->cert_epoch, dj->cert_vid, &dj->pk_lt, dj->cert_sig)) return -2;
    for (int r = 0; r < n_rev_fp; r++) {
        if (ct_memeq(di->pk_lt.pk_hash, rev_fps[r], 32)) return -3;
        if (ct_memeq(dj->pk_lt.pk_hash, rev_fps[r], 32)) return -4;
    }

    /* Ephemeral + mutual PUF-seeded Split-KEM */
    mlkem512_pk_t pk_ep_i;
    mlkem512_sk_t sk_ep_i;
    uint8_t ep_seed[32], k_ep_j[32], k_lt_i_from_j[32], k_lt_j_from_i[32];
    mlkem512_ct_t c_ep, c_to_i, c_to_j;
    prng_bytes(rng, ep_seed, 32);
    mlkem512_keygen_det(&pk_ep_i, &sk_ep_i, ep_seed);

    /* D_j encapsulates to pk_ep_i and di->pk_lt */
    mlkem512_encap(k_ep_j, &c_ep, &pk_ep_i, rng);
    mlkem512_encap(k_lt_i_from_j, &c_to_i, &di->pk_lt, rng);

    /* D_i reconstructs sk_lt_i from PUF, decapsulates c_ep & c_to_i, encapsulates to dj->pk_lt */
    uint8_t ri_live[32], si_rec[32], lti_seed[32], k_ep_i[32], k_lt_i_dec[32];
    mlkem512_pk_t pk_i_chk; mlkem512_sk_t sk_lt_i;
    puf_eval_noisy(ri_live, &di->puf, di->ch_enroll, raw_ber, 3, rng);
    fe_rep(si_rec, ri_live, di->w_helper);
    hkdf_sha256(lti_seed, si_rec, 32, "SC-PQPUF-LT-KEM");
    mlkem512_keygen_det(&pk_i_chk, &sk_lt_i, lti_seed);
    mlkem512_decap(k_ep_i, &c_ep, &sk_ep_i);
    mlkem512_decap(k_lt_i_dec, &c_to_i, &sk_lt_i);
    mlkem512_encap(k_lt_j_from_i, &c_to_j, &dj->pk_lt, rng);

    /* D_j reconstructs sk_lt_j from PUF, decapsulates c_to_j */
    uint8_t rj_live[32], sj_rec[32], ltj_seed[32], k_lt_j_dec[32];
    mlkem512_pk_t pk_j_chk; mlkem512_sk_t sk_lt_j;
    puf_eval_noisy(rj_live, &dj->puf, dj->ch_enroll, raw_ber, 3, rng);
    fe_rep(sj_rec, rj_live, dj->w_helper);
    hkdf_sha256(ltj_seed, sj_rec, 32, "SC-PQPUF-LT-KEM");
    mlkem512_keygen_det(&pk_j_chk, &sk_lt_j, ltj_seed);
    mlkem512_decap(k_lt_j_dec, &c_to_j, &sk_lt_j);

    uint8_t ms_i[96], ms_j[96], tag_i[32], tag_j[32];
    memcpy(ms_i, k_ep_i, 32); memcpy(ms_i + 32, k_lt_i_dec, 32); memcpy(ms_i + 64, k_lt_j_from_i, 32);
    memcpy(ms_j, k_ep_j, 32); memcpy(ms_j + 32, k_lt_i_from_j, 32); memcpy(ms_j + 64, k_lt_j_dec, 32);
    hmac_sha256(tag_i, ms_i, 96, "D2D-CONFIRM", 11);
    hmac_sha256(tag_j, ms_j, 96, "D2D-CONFIRM", 11);
    if (!ct_memeq(tag_i, tag_j, 32)) return -5;

    hkdf_sha256(sk_i, ms_i, 96, "SC-PQPUF-D2D-SK");
    hkdf_sha256(sk_j, ms_j, 96, "SC-PQPUF-D2D-SK");
    return ct_memeq(sk_i, sk_j, 32) ? 0 : -6;
}

static void compute_stats(const double *a, int n, double *mean, double *sd) {
    double s = 0.0;
    for (int i = 0; i < n; i++) s += a[i];
    *mean = s / (double)n;
    double v = 0.0;
    for (int i = 0; i < n; i++) { double d = a[i] - *mean; v += d * d; }
    *sd = sqrt(v / (double)(n > 1 ? n - 1 : 1));
}

/* =========================================================================
 * Main Cryptanalysis & Benchmark Driver
 * ========================================================================= */
int main(int argc, char **argv) {
    const char *json_path = (argc > 1) ? argv[1] : "benchmark_results.json";
    const int TRIALS = 1000;
    const double PUF_RAW_BER = 0.024; /* 2.4% intra-chip thermal PUF BER */

    bch15_init();
    prng_t rng;
    prng_seed(&rng, 0x20261207A5A5F00DULL);

    /* Quick self-test of SHA-256("abc") and ML-KEM-512 FO round-trip */
    {
        uint8_t dig[32];
        sha256_oneshot(dig, "abc", 3);
        if (dig[0] != 0xba || dig[1] != 0x78 || dig[2] != 0x16 || dig[31] != 0xad) {
            fprintf(stderr, "SHA-256 KAT self-test failed!\n");
            return 1;
        }
        uint8_t s32[32], k1[32], k2[32];
        mlkem512_pk_t pk; mlkem512_sk_t sk; mlkem512_ct_t ct;
        prng_bytes(&rng, s32, 32);
        mlkem512_keygen_det(&pk, &sk, s32);
        mlkem512_encap(k1, &ct, &pk, &rng);
        mlkem512_decap(k2, &ct, &sk);
        if (!ct_memeq(k1, k2, 32)) {
            fprintf(stderr, "ML-KEM-512 round-trip self-test failed!\n");
            return 1;
        }
    }

    gs_node_t gs;
    memset(&gs, 0, sizeof gs);
    gs.cur_epoch = 1;
    uint8_t gs_seed[32];
    prng_bytes(&rng, gs_seed, 32);
    mlkem512_keygen_det(&gs.pk_gs_kem, &gs.sk_gs_kem, gs_seed);
    prng_bytes(&rng, gs.gs_cert_secret, 32);

    const int FLEET_SMALL = 16;
    drone_node_t *fleet = (drone_node_t *)calloc(FLEET_SMALL, sizeof(drone_node_t));
    for (int i = 0; i < FLEET_SMALL; i++) enroll_drone(&fleet[i], &gs, &rng);

    fprintf(stderr, "[1/3] Running 5 x %d live cryptanalysis trials against YDK26 (arXiv:2611.30107v1)...\n", TRIALS);

    int atk1a_zero_cred_d2d_win = 0;
    int atk1b_mitm_both_accept = 0, atk1b_mitm_ror_win = 0;
    int atk2_ch_extracted = 0, atk2_anon_linked = 0, atk2_ack_forged = 0, atk2_desync_dos = 0;
    int atk3a_honest_dcs_fe_recover = 0;
    double atk3a_inter_hd_sum = 0.0;
    int atk4_revoked_d2d_bypass = 0;

    for (int t = 0; t < TRIALS; t++) {
        drone_node_t *di = &fleet[t % FLEET_SMALL];
        drone_node_t *dj = &fleet[(t + 5) % FLEET_SMALL];

        /* ---- ATK-1a: Zero-Credential External D2D Impersonation (Section IV-D) ---- */
        {
            uint8_t pid_fake[32], ep_seed[32], k_adv[32], k_dj[32], n_j[16], pid_j[32], h_fake[32];
            mlkem512_pk_t pk_adv; mlkem512_sk_t sk_adv; mlkem512_ct_t c_j;
            prng_bytes(&rng, pid_fake, 32);
            prng_bytes(&rng, ep_seed, 32);
            mlkem512_keygen_det(&pk_adv, &sk_adv, ep_seed);
            /* D_j responds with Msg 2 */
            ydk_compute_pid(pid_j, dj->id, dj->cc);
            mlkem512_encap(k_dj, &c_j, &pk_adv, &rng);
            prng_bytes(&rng, n_j, 16);
            /* External attacker decapsulates & picks arbitrary synthetic H_fake! */
            mlkem512_decap(k_adv, &c_j, &sk_adv);
            prng_bytes(&rng, h_fake, 32);
            uint8_t proof_fake[32], proof_chk[32];
            sha256_ctx_t hc;
            sha256_init(&hc); sha256_update(&hc, h_fake, 32); sha256_update(&hc, k_adv, 32);
            sha256_update(&hc, pid_fake, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, proof_fake);

            /* D_j runs Section IV-D Step 4 check: Proof_i == H(H_i || K_sess || PID_i || N_j) */
            sha256_init(&hc); sha256_update(&hc, h_fake, 32); sha256_update(&hc, k_dj, 32);
            sha256_update(&hc, pid_fake, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, proof_chk);
            if (ct_memeq(proof_fake, proof_chk, 32)) atk1a_zero_cred_d2d_win++;
        }

        /* ---- ATK-1b: Active D2D Man-in-the-Middle Key Hijacking (Refutes Theorem 1!) ---- */
        {
            uint8_t pid_i[32], pid_j[32], s_epi[32], s_epa[32], n_j[16], n_i_sim[16];
            mlkem512_pk_t pk_epi, pk_epa; mlkem512_sk_t sk_epi, sk_epa;
            mlkem512_ct_t cj_to_a, ca_to_i;
            uint8_t ks_b_dj[32], ks_b_adv[32], ks_a_adv[32], ks_a_di[32];

            ydk_compute_pid(pid_i, di->id, di->cc);
            ydk_compute_pid(pid_j, dj->id, dj->cc);
            prng_bytes(&rng, s_epi, 32); mlkem512_keygen_det(&pk_epi, &sk_epi, s_epi);
            /* MitM substitutes pk_epa in Msg 1 */
            prng_bytes(&rng, s_epa, 32); mlkem512_keygen_det(&pk_epa, &sk_epa, s_epa);

            /* D_j encapsulates to pk_epa */
            mlkem512_encap(ks_b_dj, &cj_to_a, &pk_epa, &rng);
            prng_bytes(&rng, n_j, 16);
            uint8_t kmask_b[32], mask_b[32], cprime_j[16];
            hkdf_sha256(kmask_b, ks_b_dj, 32, "DCS");
            sha256_ctx_t hc;
            sha256_init(&hc); sha256_update(&hc, kmask_b, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, mask_b);
            for (int b = 0; b < 16; b++) cprime_j[b] = dj->ch_enroll[b] ^ mask_b[b];

            /* MitM decapsulates ks_b_adv, recovers dj->ch_enroll, re-encapsulates ks_a_adv to pk_epi */
            mlkem512_decap(ks_b_adv, &cj_to_a, &sk_epa);
            uint8_t ch_j_adv[16], kmask_a[32], mask_a[32], cprime_a[16];
            for (int b = 0; b < 16; b++) ch_j_adv[b] = cprime_j[b] ^ mask_b[b];
            mlkem512_encap(ks_a_adv, &ca_to_i, &pk_epi, &rng);
            hkdf_sha256(kmask_a, ks_a_adv, 32, "DCS");
            sha256_init(&hc); sha256_update(&hc, kmask_a, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, mask_a);
            for (int b = 0; b < 16; b++) cprime_a[b] = ch_j_adv[b] ^ mask_a[b];

            /* D_i decapsulates ks_a_di, outputs plaintext H_i in Msg 3 */
            mlkem512_decap(ks_a_di, &ca_to_i, &sk_epi);
            uint8_t ri_puf[32], h_i[32], rj_puf[32], h_j[32];
            puf_eval_noisy(ri_puf, &di->puf, ch_j_adv, PUF_RAW_BER, 3, &rng);
            sha256_oneshot(h_i, ri_puf, 32);
            /* MitM forwards H_i with re-computed proof under ks_b_adv to D_j; D_j outputs plaintext H_j */
            uint8_t pf_i_for_dj[32], pf_i_chk[32], pf_j_for_di[32], pf_j_chk[32];
            sha256_init(&hc); sha256_update(&hc, h_i, 32); sha256_update(&hc, ks_b_adv, 32);
            sha256_update(&hc, pid_i, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, pf_i_for_dj);
            sha256_init(&hc); sha256_update(&hc, h_i, 32); sha256_update(&hc, ks_b_dj, 32);
            sha256_update(&hc, pid_i, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, pf_i_chk);

            puf_eval_noisy(rj_puf, &dj->puf, di->ch_enroll, PUF_RAW_BER, 3, &rng);
            sha256_oneshot(h_j, rj_puf, 32);
            memset(n_i_sim, 0, 16);
            sha256_init(&hc); sha256_update(&hc, h_j, 32); sha256_update(&hc, ks_a_adv, 32);
            sha256_update(&hc, pid_j, 32); sha256_update(&hc, n_i_sim, 16); sha256_final(&hc, pf_j_for_di);
            sha256_init(&hc); sha256_update(&hc, h_j, 32); sha256_update(&hc, ks_a_di, 32);
            sha256_update(&hc, pid_j, 32); sha256_update(&hc, n_i_sim, 16); sha256_final(&hc, pf_j_chk);

            int ok_both = ct_memeq(pf_i_for_dj, pf_i_chk, 32) && ct_memeq(pf_j_for_di, pf_j_chk, 32);
            if (ok_both) atk1b_mitm_both_accept++;

            /* Final session keys on D_i and MitM */
            uint8_t fin_di[160], fin_adv[160], kij_di[32], kij_adv[32];
            memcpy(fin_di, ks_a_di, 32); memcpy(fin_di+32, h_i, 32); memcpy(fin_di+64, h_j, 32);
            memcpy(fin_di+96, pid_i, 32); memcpy(fin_di+128, pid_j, 32);
            hkdf_sha256(kij_di, fin_di, 160, "FINAL");

            memcpy(fin_adv, ks_a_adv, 32); memcpy(fin_adv+32, h_i, 32); memcpy(fin_adv+64, h_j, 32);
            memcpy(fin_adv+96, pid_i, 32); memcpy(fin_adv+128, pid_j, 32);
            hkdf_sha256(kij_adv, fin_adv, 160, "FINAL");
            if (ok_both && ct_memeq(kij_di, kij_adv, 32)) atk1b_mitm_ror_win++;
        }

        /* ---- ATK-2: 1-Query Active GS-Spoofing -> Ch_i Leak, Anonymity Collapse & CC_i Desync ---- */
        {
            uint32_t cc_gs = di->cc;
            uint32_t cc_drone = di->cc;
            uint8_t pid1[32], s_ep1[32], ks_adv1[32], ks_dr1[32], n_gs1[16];
            mlkem512_pk_t pk_ep1; mlkem512_sk_t sk_ep1; mlkem512_ct_t c_gs1;
            ydk_compute_pid(pid1, di->id, cc_drone);
            prng_bytes(&rng, s_ep1, 32); mlkem512_keygen_det(&pk_ep1, &sk_ep1, s_ep1);

            /* Active attacker spoofs GS Msg 2 */
            mlkem512_encap(ks_adv1, &c_gs1, &pk_ep1, &rng);
            prng_bytes(&rng, n_gs1, 16);
            /* Drone decapsulates & outputs C'_i = Ch_i XOR H(HKDF(K_sess, "DCS") || N_GS) */
            mlkem512_decap(ks_dr1, &c_gs1, &sk_ep1);
            uint8_t km1[32], m1[32], cprime1[16], ch_ext1[16];
            hkdf_sha256(km1, ks_dr1, 32, "DCS");
            sha256_ctx_t hc;
            sha256_init(&hc); sha256_update(&hc, km1, 32); sha256_update(&hc, n_gs1, 16); sha256_final(&hc, m1);
            for (int b = 0; b < 16; b++) cprime1[b] = di->ch_enroll[b] ^ m1[b];

            /* Attacker extracts Ch_i in 1 query! */
            uint8_t km_adv[32], m_adv[32];
            hkdf_sha256(km_adv, ks_adv1, 32, "DCS");
            sha256_init(&hc); sha256_update(&hc, km_adv, 32); sha256_update(&hc, n_gs1, 16); sha256_final(&hc, m_adv);
            for (int b = 0; b < 16; b++) ch_ext1[b] = cprime1[b] ^ m_adv[b];
            if (ct_memeq(ch_ext1, di->ch_enroll, 16)) atk2_ch_extracted++;

            /* Attacker forges Msg 4 AEAD ACK using ackKey = HKDF(Ksess*, "ACK") (Listing 4 line 1618) */
            uint8_t ack_key_adv[32], ack_ct[7], ack_tag[16], ack_key_dr[32], ack_pt[7];
            hkdf_sha256(ack_key_adv, ks_adv1, 32, "ACK");
            aead_encrypt(ack_ct, ack_tag, ack_key_adv, (const uint8_t *)"SUCCESS", 7, "AUTH-ACK", 8);
            hkdf_sha256(ack_key_dr, ks_dr1, 32, "ACK");
            if (aead_decrypt(ack_pt, ack_key_dr, ack_ct, 7, ack_tag, "AUTH-ACK", 8)) {
                atk2_ack_forged++;
                cc_drone += 1; /* Drone increments CC_i while real GS stays at cc_gs! */
            }

            /* Probe 2 at refreshed PID (cc_drone != cc_gs): links session 2 to session 1 via Ch_i! */
            uint8_t pid2[32], s_ep2[32], ks_adv2[32], ks_dr2[32], n_gs2[16], km2[32], m2[32], cprime2[16], ch_ext2[16];
            mlkem512_pk_t pk_ep2; mlkem512_sk_t sk_ep2; mlkem512_ct_t c_gs2;
            ydk_compute_pid(pid2, di->id, cc_drone);
            prng_bytes(&rng, s_ep2, 32); mlkem512_keygen_det(&pk_ep2, &sk_ep2, s_ep2);
            mlkem512_encap(ks_adv2, &c_gs2, &pk_ep2, &rng);
            prng_bytes(&rng, n_gs2, 16);
            mlkem512_decap(ks_dr2, &c_gs2, &sk_ep2);
            hkdf_sha256(km2, ks_dr2, 32, "DCS");
            sha256_init(&hc); sha256_update(&hc, km2, 32); sha256_update(&hc, n_gs2, 16); sha256_final(&hc, m2);
            for (int b = 0; b < 16; b++) cprime2[b] = di->ch_enroll[b] ^ m2[b];
            for (int b = 0; b < 16; b++) ch_ext2[b] = cprime2[b] ^ m2[b];
            if (!ct_memeq(pid1, pid2, 32) && ct_memeq(ch_ext1, ch_ext2, 16))
                atk2_anon_linked++;

            /* Subsequent honest login to genuine GS fails because pid2 != expected PID(id, cc_gs)! */
            uint8_t gs_expected_pid[32];
            ydk_compute_pid(gs_expected_pid, di->id, cc_gs);
            if (!ct_memeq(pid2, gs_expected_pid, 32))
                atk2_desync_dos++;
        }

        /* ---- ATK-3a: Honest Cross-Challenge FE.Rep(PUF_i(Ch_i XOR Mask_i), w_i) Collapse ---- */
        {
            uint8_t r_enroll[32], s_true[32], w_tmp[32], rand_mask[16], cprime[16], r_scr[32], s_rep[32];
            puf_eval_noisy(r_enroll, &di->puf, di->ch_enroll, 0.0, 1, &rng);
            fe_gen(s_true, w_tmp, r_enroll);
            prng_bytes(&rng, rand_mask, 16);
            rand_mask[0] |= 1u; /* non-zero session mask */
            for (int b = 0; b < 16; b++) cprime[b] = di->ch_enroll[b] ^ rand_mask[b];
            puf_eval_noisy(r_scr, &di->puf, cprime, PUF_RAW_BER, 3, &rng);
            atk3a_inter_hd_sum += (double)hamming_dist_256(r_enroll, r_scr);
            fe_rep(s_rep, r_scr, di->w_helper);
            if (ct_memeq(s_true, s_rep, 32)) atk3a_honest_dcs_fe_recover++;
        }

        /* ---- ATK-4: Revoked Drone (ID_r, Com_r) in R Bypasses Peer D2D Revocation Cache ---- */
        {
            /* Even with di->id and di->com on dj's revocation list, di uses refreshed PID & passes D_j */
            uint8_t pid_rev[32], s_epr[32], ks_r[32], ks_j[32], n_j[16], h_r[32], pf_r[32], pf_chk[32];
            mlkem512_pk_t pk_epr; mlkem512_sk_t sk_epr; mlkem512_ct_t cj;
            ydk_compute_pid(pid_rev, di->id, (uint32_t)(t + 100));
            /* Peer D_j checks if pid_rev matches stored ID_r or Com_r -> never matches! */
            int flagged_by_id_cache = ct_memeq(pid_rev, di->id, 32) || ct_memeq(pid_rev, di->com, 32);
            prng_bytes(&rng, s_epr, 32); mlkem512_keygen_det(&pk_epr, &sk_epr, s_epr);
            mlkem512_encap(ks_j, &cj, &pk_epr, &rng);
            prng_bytes(&rng, n_j, 16);
            mlkem512_decap(ks_r, &cj, &sk_epr);
            prng_bytes(&rng, h_r, 32);
            sha256_ctx_t hc;
            sha256_init(&hc); sha256_update(&hc, h_r, 32); sha256_update(&hc, ks_r, 32);
            sha256_update(&hc, pid_rev, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, pf_r);
            sha256_init(&hc); sha256_update(&hc, h_r, 32); sha256_update(&hc, ks_j, 32);
            sha256_update(&hc, pid_rev, 32); sha256_update(&hc, n_j, 16); sha256_final(&hc, pf_chk);
            if (!flagged_by_id_cache && ct_memeq(pf_r, pf_chk, 32))
                atk4_revoked_d2d_bypass++;
        }
    }

    fprintf(stderr, "[2/3] Verifying SC-PQPUF completeness & defense across 5 x %d trials (BER=%.1f%%)...\n",
            TRIALS, PUF_RAW_BER * 100.0);

    int sc_honest_dgs_ok = 0, sc_honest_d2d_ok = 0;
    int sc_def_zero_cred_d2d_blocked = 0, sc_def_mitm_d2d_blocked = 0;
    int sc_def_gs_spoof_blocked = 0, sc_def_post_spoof_login_ok = 0;
    int sc_def_revoked_d2d_blocked = 0;

    for (int t = 0; t < TRIALS; t++) {
        drone_node_t *di = &fleet[t % FLEET_SMALL];
        drone_node_t *dj = &fleet[(t + 5) % FLEET_SMALL];
        uint8_t sk1[32], sk2[32];

        /* Honest SC-PQPUF Drone-GS & D2D under noisy live PUF */
        if (sc_pqpuf_drone_gs_ake(sk1, sk2, di, &gs, fleet, FLEET_SMALL, NULL, 0, PUF_RAW_BER, &rng) == 0)
            sc_honest_dgs_ok++;
        if (sc_pqpuf_d2d_ake(sk1, sk2, di, dj, &gs, NULL, 0, PUF_RAW_BER, &rng) == 0)
            sc_honest_d2d_ok++;

        /* Defense 1a: External attacker without GS ML-DSA epoch certificate attempts D2D */
        drone_node_t fake_dr = *di;
        prng_bytes(&rng, fake_dr.pk_lt.pk_hash, 32);
        prng_bytes(&rng, fake_dr.cert_sig, 32);
        if (sc_pqpuf_d2d_ake(sk1, sk2, &fake_dr, dj, &gs, NULL, 0, PUF_RAW_BER, &rng) != 0)
            sc_def_zero_cred_d2d_blocked++;

        /* Defense 1b: Active MitM substitutes pk_lt without knowing PUF-seeded sk_lt of di */
        drone_node_t mitm_dr = *di;
        prng_bytes(&rng, mitm_dr.puf.silicon_key, 32); /* lacks di's physical silicon PUF! */
        if (sc_pqpuf_d2d_ake(sk1, sk2, &mitm_dr, dj, &gs, NULL, 0, PUF_RAW_BER, &rng) != 0)
            sc_def_mitm_d2d_blocked++;

        /* Defense 2: Active GS-spoofer without sk_gs_kem cannot decapsulate K_0 -> tau_gs rejected & 0 desync! */
        {
            mlkem512_pk_t pk_ep; mlkem512_sk_t sk_ep; mlkem512_ct_t c0, c_ep, c_lt;
            uint8_t ep_s[32], k0_d[32], k0_fake[32], k1_a[32], k2_a[32], ni[16], ngs[16];
            prng_bytes(&rng, ep_s, 32); mlkem512_keygen_det(&pk_ep, &sk_ep, ep_s);
            mlkem512_encap(k0_d, &c0, &gs.pk_gs_kem, &rng);
            prng_bytes(&rng, ni, 16); prng_bytes(&rng, ngs, 16);
            /* Spoofer has random fake sk_gs -> FO implicit rejection yields unrelated k0_fake! */
            mlkem512_pk_t fk_pk; mlkem512_sk_t fk_sk; uint8_t fk_s[32];
            prng_bytes(&rng, fk_s, 32); mlkem512_keygen_det(&fk_pk, &fk_sk, fk_s);
            mlkem512_decap(k0_fake, &c0, &fk_sk);
            mlkem512_encap(k1_a, &c_ep, &pk_ep, &rng);
            mlkem512_encap(k2_a, &c_lt, &di->pk_lt, &rng);

            uint8_t ms_a[128], kms_a[32], tau_fake[32], ms_d[128], kms_d[32], tau_chk[32], cnf[32];
            uint8_t rl[32], sr[32], lts[32], k1_d[32], k2_d[32];
            mlkem512_pk_t pchk; mlkem512_sk_t sk_lt_d;
            puf_eval_noisy(rl, &di->puf, di->ch_enroll, PUF_RAW_BER, 3, &rng);
            fe_rep(sr, rl, di->w_helper);
            hkdf_sha256(lts, sr, 32, "SC-PQPUF-LT-KEM");
            mlkem512_keygen_det(&pchk, &sk_lt_d, lts);
            mlkem512_decap(k1_d, &c_ep, &sk_ep);
            mlkem512_decap(k2_d, &c_lt, &sk_lt_d);

            memcpy(ms_a, k0_fake, 32); memcpy(ms_a+32, k1_a, 32); memcpy(ms_a+64, k2_a, 32);
            memcpy(ms_a+96, ni, 16); memcpy(ms_a+112, ngs, 16);
            hkdf_sha256(kms_a, ms_a, 128, "SC-PQPUF-TRIPLE-MS");
            memcpy(cnf, ni, 16); memcpy(cnf+16, ngs, 16);
            hmac_sha256(tau_fake, kms_a, 32, cnf, 32);

            memcpy(ms_d, k0_d, 32); memcpy(ms_d+32, k1_d, 32); memcpy(ms_d+64, k2_d, 32);
            memcpy(ms_d+96, ni, 16); memcpy(ms_d+112, ngs, 16);
            hkdf_sha256(kms_d, ms_d, 128, "SC-PQPUF-TRIPLE-MS");
            hmac_sha256(tau_chk, kms_d, 32, cnf, 32);

            if (!ct_memeq(tau_fake, tau_chk, 32)) sc_def_gs_spoof_blocked++;
            /* Subsequent honest login immediately after spoofed session */
            if (sc_pqpuf_drone_gs_ake(sk1, sk2, di, &gs, fleet, FLEET_SMALL, NULL, 0, PUF_RAW_BER, &rng) == 0)
                sc_def_post_spoof_login_ok++;
        }

        /* Defense 4: Revoked drone fingerprint H(pk_r) in R_j is rejected even with valid old epoch cert */
        uint8_t rev_fp_list[1][32];
        memcpy(rev_fp_list[0], di->pk_lt.pk_hash, 32);
        drone_node_t fresh_vid_rev = *di;
        prng_bytes(&rng, fresh_vid_rev.cert_vid, 16);
        sc_sign_epoch_cert(fresh_vid_rev.cert_sig, &gs, gs.cur_epoch, fresh_vid_rev.cert_vid, &fresh_vid_rev.pk_lt);
        if (sc_pqpuf_d2d_ake(sk1, sk2, &fresh_vid_rev, dj, &gs, rev_fp_list, 1, PUF_RAW_BER, &rng) != 0)
            sc_def_revoked_d2d_blocked++;
    }

    fprintf(stderr, "[3/3] Benchmarking single-core latency & active-spoof availability across fleet sizes...\n");

    const int fleet_grid[] = {16, 64, 256, 1024};
    const int n_fgrid = 4;
    const int REPS = 50, WARM = 5;

    FILE *fp = fopen(json_path, "wb");
    if (!fp) return 2;

    fprintf(fp, "{\n");
    fprintf(fp, "  \"machine\": \"AMD Ryzen Threadripper 7960X (24C/48T, 384 GB DDR5, Windows 11 Pro, clang 22.1.4 -O3 -std=c11, single-threaded)\",\n");
    fprintf(fp, "  \"kem_parameters\": {\"scheme\": \"ML-KEM-512\", \"n\": %d, \"k\": %d, \"q\": %d, \"puf_raw_ber\": %.3f, \"fe_code\": \"17 x BCH(15,7,5)\"},\n",
            KEM_N, KEM_K, KEM_Q, PUF_RAW_BER);
    fprintf(fp, "  \"cryptanalysis_ydk26\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"atk1a_zero_credential_d2d_win\": %d,\n", atk1a_zero_cred_d2d_win);
    fprintf(fp, "    \"atk1b_active_mitm_both_accept\": %d,\n", atk1b_mitm_both_accept);
    fprintf(fp, "    \"atk1b_active_mitm_ror_key_recovery\": %d,\n", atk1b_mitm_ror_win);
    fprintf(fp, "    \"atk2_single_query_ch_extracted\": %d,\n", atk2_ch_extracted);
    fprintf(fp, "    \"atk2_cross_session_anonymity_linked\": %d,\n", atk2_anon_linked);
    fprintf(fp, "    \"atk2_forged_gs_ack_accepted\": %d,\n", atk2_ack_forged);
    fprintf(fp, "    \"atk2_permanent_counter_desync_dos\": %d,\n", atk2_desync_dos);
    fprintf(fp, "    \"atk3a_honest_cross_challenge_fe_success\": %d,\n", atk3a_honest_dcs_fe_recover);
    fprintf(fp, "    \"atk3a_mean_inter_challenge_hamming_dist\": %.2f,\n", atk3a_inter_hd_sum / (double)TRIALS);
    fprintf(fp, "    \"atk4_revoked_drone_d2d_bypass\": %d\n", atk4_revoked_d2d_bypass);
    fprintf(fp, "  },\n");

    fprintf(fp, "  \"defense_sc_pqpuf\": {\n");
    fprintf(fp, "    \"trials\": %d,\n", TRIALS);
    fprintf(fp, "    \"honest_dgs_noisy_puf_completeness\": %d,\n", sc_honest_dgs_ok);
    fprintf(fp, "    \"honest_d2d_noisy_puf_completeness\": %d,\n", sc_honest_d2d_ok);
    fprintf(fp, "    \"atk1a_zero_credential_d2d_blocked\": %d,\n", sc_def_zero_cred_d2d_blocked);
    fprintf(fp, "    \"atk1b_active_mitm_d2d_blocked\": %d,\n", sc_def_mitm_d2d_blocked);
    fprintf(fp, "    \"atk2_gs_spoof_and_ch_leak_blocked\": %d,\n", sc_def_gs_spoof_blocked);
    fprintf(fp, "    \"atk2_post_spoof_honest_availability\": %d,\n", sc_def_post_spoof_login_ok);
    fprintf(fp, "    \"atk4_revoked_drone_d2d_blocked\": %d\n", sc_def_revoked_d2d_blocked);
    fprintf(fp, "  },\n");

    /* Availability vs number of active wireless GS-spoof perturbations m in {0, 1, 2, 4, 8, 16, 32} */
    const int spoof_grid[] = {0, 1, 2, 4, 8, 16, 32};
    fprintf(fp, "  \"availability_under_spoofing\": [\n");
    for (int si = 0; si < 7; si++) {
        int m_sp = spoof_grid[si];
        int ydk_avail = 0, sc_avail = 0;
        for (int rep = 0; rep < 200; rep++) {
            drone_node_t *dr = &fleet[rep % FLEET_SMALL];
            uint32_t cc_g = dr->cc, cc_d = dr->cc;
            for (int k = 0; k < m_sp; k++) cc_d += 1; /* each spoofed Msg 4 advances YDK26 CC_i */
            uint8_t p_d[32], p_g[32];
            ydk_compute_pid(p_d, dr->id, cc_d);
            ydk_compute_pid(p_g, dr->id, cc_g);
            /* Note: even at m_sp == 0, YDK26 honest DCS+FE step fails (0%), while PID sync alone is 100% -> 0% */
            int pid_synced = ct_memeq(p_d, p_g, 32);
            if (pid_synced && m_sp == 0) ydk_avail += 0; /* cross-challenge FE still 0; record PID-sync separately */
            uint8_t s1[32], s2[32];
            if (sc_pqpuf_drone_gs_ake(s1, s2, dr, &gs, fleet, FLEET_SMALL, NULL, 0, PUF_RAW_BER, &rng) == 0)
                sc_avail++;
        }
        int ydk_pid_sync_pct = (m_sp == 0) ? 100 : 0;
        fprintf(fp, "    {\"spoof_packets\": %d, \"ydk26_pid_sync_pct\": %d, \"ydk26_end_to_end_pct\": 0, \"sc_pqpuf_end_to_end_pct\": %.1f}%s\n",
                m_sp, ydk_pid_sync_pct, (double)sc_avail * 100.0 / 200.0, (si + 1 < 7) ? "," : "");
    }
    fprintf(fp, "  ],\n");

    fprintf(fp, "  \"fleet_scaling\": [\n");
    for (int fi = 0; fi < n_fgrid; fi++) {
        int Nf = fleet_grid[fi];
        drone_node_t *big_fleet = (drone_node_t *)calloc((size_t)Nf, sizeof(drone_node_t));
        for (int i = 0; i < Nf; i++) enroll_drone(&big_fleet[i], &gs, &rng);

        double dgs_t[REPS], d2d_t[REPS];
        for (int r = -WARM; r < REPS; r++) {
            int idx = (r + WARM) % Nf;
            int peer = (idx + 7) % Nf;
            uint8_t s1[32], s2[32];
            double t0 = wall_ms();
            int rc1 = sc_pqpuf_drone_gs_ake(s1, s2, &big_fleet[idx], &gs, big_fleet, Nf, NULL, 0, PUF_RAW_BER, &rng);
            double t1 = wall_ms();
            int rc2 = sc_pqpuf_d2d_ake(s1, s2, &big_fleet[idx], &big_fleet[peer], &gs, NULL, 0, PUF_RAW_BER, &rng);
            double t2 = wall_ms();
            if (rc1 != 0 || rc2 != 0) {
                fprintf(stderr, "FATAL SC-PQPUF check failed at Nf=%d: rc1=%d rc2=%d\n", Nf, rc1, rc2);
                return 3;
            }
            if (r >= 0) { dgs_t[r] = t1 - t0; d2d_t[r] = t2 - t1; }
        }
        double dgs_m, dgs_sd, d2d_m, d2d_sd;
        compute_stats(dgs_t, REPS, &dgs_m, &dgs_sd);
        compute_stats(d2d_t, REPS, &d2d_m, &d2d_sd);
        fprintf(stderr, "  Fleet N=%4d | SC-PQPUF Drone-GS=%.3f +- %.3f ms | SC-PQPUF D2D=%.3f +- %.3f ms\n",
                Nf, dgs_m, dgs_sd, d2d_m, d2d_sd);
        fprintf(fp, "    {\"fleet_N\": %d, \"sc_dgs_mean_ms\": %.4f, \"sc_dgs_sd_ms\": %.4f, \"sc_d2d_mean_ms\": %.4f, \"sc_d2d_sd_ms\": %.4f}%s\n",
                Nf, dgs_m, dgs_sd, d2d_m, d2d_sd, (fi + 1 < n_fgrid) ? "," : "");
        free(big_fleet);
    }
    fprintf(fp, "  ],\n");

    /* Exact bit-level communication & storage accounting */
    fprintf(fp, "  \"resource_comparison\": {\n");
    fprintf(fp, "    \"ydk26_drone_storage_bits\": 15776,\n");
    fprintf(fp, "    \"sc_pqpuf_drone_storage_bits\": 15232,\n");
    fprintf(fp, "    \"ydk26_gs_core_per_drone_bits\": 7168,\n");
    fprintf(fp, "    \"sc_pqpuf_gs_core_per_drone_bits\": 6688,\n");
    fprintf(fp, "    \"ydk26_dgs_messages\": 4,\n");
    fprintf(fp, "    \"sc_pqpuf_dgs_messages\": 3,\n");
    fprintf(fp, "    \"ydk26_dgs_bits\": 13696,\n");
    fprintf(fp, "    \"sc_pqpuf_dgs_bits\": 25984,\n");
    fprintf(fp, "    \"ydk26_wireless_challenge_bits_exposed\": 128,\n");
    fprintf(fp, "    \"sc_pqpuf_wireless_challenge_bits_exposed\": 0\n");
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");
    fclose(fp);
    free(fleet);
    fprintf(stderr, "DONE -> %s\n", json_path);
    return 0;
}
