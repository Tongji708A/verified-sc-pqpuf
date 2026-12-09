# Verified SC-PQPUF: Cryptanalysis of Unbound Kyber-PUF UAV Key Agreement (arXiv:2611.30107v1), Same-Challenge Split-KEM Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-sc-pqpuf/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sc-pqpuf/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/SC-PQPUF-Preliminary-Draft.pdf`](paper/SC-PQPUF-Preliminary-Draft.pdf)), reproducible native C11 ML-KEM-512 + BCH PUF cryptanalysis and benchmark code ([`experiments/sc_pqpuf_eval.c`](experiments/sc_pqpuf_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedSCPQPUF/`](VerifiedSCPQPUF)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Quantum-Resilient, PUF-Based, and Anonymity-Preserving Authentication and Key Agreement Scheme for UAV Networks* ([arXiv:2611.30107v1](https://arxiv.org/abs/2611.30107)) by Bhavik Yadav, Bhavya Dixit, and Gaurav S. Kasbekar—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/SC-PQPUF-Preliminary-Draft.pdf`**](paper/SC-PQPUF-Preliminary-Draft.pdf) — *Split-KEM Post-Quantum PUF Key Agreement via Unbound-Encapsulation Cryptanalysis and Same-Challenge Repair* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_puf_ake_eval.pdf`](paper/figures/fig_puf_ake_eval.pdf).
- **Self-Contained Native C11 `ML-KEM-512` + `17×BCH(15,7,5)` Fuzzy Extractor & Cryptanalysis Suite**: [`experiments/sc_pqpuf_eval.c`](experiments/sc_pqpuf_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedSCPQPUF/`](VerifiedSCPQPUF) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedSCPQPUF/Audit/Axioms.lean`](VerifiedSCPQPUF/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2611.30107v1` (`YDK26`) & How We Improved Them in `SC-PQPUF`

While mechanizing the security claims (Theorem 1 RoR bound and Section VI ProVerif queries `Q1–Q4`) and protocol steps (Sections IV-B through IV-E) of `YDK26` ([arXiv:2611.30107v1](https://arxiv.org/abs/2611.30107)), we uncovered **five protocol, coding-theoretic, and symbolic-model breakdowns**, and constructed **`SC-PQPUF`** (*Split-KEM Authenticated Post-Quantum PUF Key Agreement*) to repair all five:

1. **`ATK-1` — Zero-Credential D2D Impersonation & Active Man-in-the-Middle Session-Key Compromise (Refutes `Theorem 1`)**:
   - **Problem in `YDK26`**: In Section IV-D, initiator `D_i` broadcasts an unauthenticated ephemeral Kyber-512 public key `{PID_i, pk_i^ep}`, responder `D_j` returns `Proof_j = H(K_sess || PID_i || PID_j || N_j)` containing zero responder secret, and Msgs 3–4 transmit `H_i` and `H_j` **in plaintext** alongside `Proof_i = H(H_i || K_sess || PID_i || N_j)`. Consequently, any external attacker holding **zero PUF hardware and zero enrollment** picks arbitrary `(PID_fake, H_fake)` and passes `D_j`'s verification in **`1000/1000` (`100.0%`)** trials; meanwhile, an active MitM substituting `pk_A^ep` in Msg 1 hijacks both honest peers and recovers both final session keys `K_ij` in **`1000/1000` (`100.0%`)** trials (`Adv^AKE = 1.000`, refuting Theorem 1). Moreover, Step 4 instructs `D_j` to evaluate `PUF_j(Ch_i)` and hash `N_i`, neither of which was ever transmitted.
   - **Improvement in `SC-PQPUF`**: Encrypts ML-DSA-44 signed epoch credentials inside an ephemeral ML-KEM-512 tunnel and performs **mutual PUF-seeded long-term ML-KEM-512 encapsulation** (`c_{j->i}, c_{i->j}`), blocking **`1000/1000` (`100.0%`)** of zero-credential forgeries and **`1000/1000` (`100.0%`)** of active MitM attacks.

2. **`ATK-2` — Single-Query Active GS-Spoofing Recovering Lifetime `Ch_i`, Anonymity Linkability & Permanent Counter Desynchronization DoS**:
   - **Problem in `YDK26`**: In Section IV-C and Listing 4, GS Msg 2 `{c_GS, N_GS}` carries zero GS authentication, and Msg 4's AEAD key `ackKey = HKDF(K_sess, "ACK")` depends solely on `K_sess` (without `s_i` or `sk_GS`). An active wireless attacker intercepts Msg 1 `{PID_i, pk_i^ep}`, encapsulates `(K_sess*, c_GS*)` itself, receives `C'_i = Ch_i XOR Mask_i*` in Msg 3, and extracts the drone's **immutable lifetime challenge `Ch_i`** in **1 packet (`1000/1000 = 100.0%`)**, linking refreshed pseudonyms across sessions (`1000/1000 = 100.0%`) and forging Msg 4 (`1000/1000`) to advance `CC_i` on the drone—**permanently locking out subsequent honest GS logins (`1000/1000 = 100.0%` DoS)**.
   - **Improvement in `SC-PQPUF`**: Never transmits `Ch_i` over wireless in any form (`0` wireless challenge bits) and replaces stateful counters `CC_i` with a **stateless randomized ML-KEM-512 + AEAD identity envelope** `Env_i` under `pk_GS^kem` (`K_0`), blocking **`1000/1000` (`100.0%`)** of GS-spoof attempts and maintaining **`1000/1000` (`100.0%`)** post-spoof login availability (`0%` desync DoS).

3. **`ATK-3` — Cross-Challenge Fuzzy-Extractor Capacity Collapse & GS Missing-Secret Deadlock (`0%` Honest Completeness)**:
   - **Problem in `YDK26`**: Step 4 evaluates `R'_i = PUF_i(Ch_i XOR Mask_i)` on a **different** 128-bit challenge `C'_i != Ch_i` and calls `s_i = FE.Rep(R'_i, w_i)` against helper data `w_i` enrolled at `Ch_i`. Because inter-challenge PUF responses differ in `~50%` of bits (measured mean **`128.43 / 256` bits** = `50.17%`), `wt_H(R'_i XOR Res_i)` exceeds every valid bounded-distance fuzzy-extractor radius `t <= 63` (`Pr < 1.6e-15`), yielding **`0/1000` (`0.0%`)** honest secret recovery. Simultaneously, Section IV-B erases `s_i` and CRPs from GS (storing only `(ID_i, pk_i, Com_i)`), leaving Step 5 verification of `Proof_i = H(R'_i || ...)` uncomputable without the drone's silicon chip.
   - **Improvement in `SC-PQPUF`**: Evaluates `PUF_i(Ch_i)` strictly internally at the enrolled challenge `Ch_i` (`3`-sample temporal majority vote + `17 × BCH(15, 7, d=5)` syndrome decoding, tolerating `2.4%` raw thermal PUF BER with `< 3.9e-5` failure), deterministically regenerates `(pk_i, sk_i)` transiently in RAM (`0` bits of stored `sk_i` in flash!), and achieves **`1000/1000` (`100.0%`)** Drone–GS and **`1000/1000` (`100.0%`)** D2D noisy-silicon completeness while GS stores only public `(ID_i, pk_i, ep_i)`.

4. **`ATK-4` — Unlinkable-PID Peer Revocation Bypass**:
   - **Problem in `YDK26`**: Section IV-E broadcasts `(ID_r, Com_r)` to peer caches `R_j`, whereas D2D packets carry only unlinkable `PID_r^(t)` and unverified `H_r`, allowing revoked drones to establish D2D sessions in **`1000/1000` (`100.0%`)** trials.
   - **Improvement in `SC-PQPUF`**: Distributes 32-byte public-key fingerprints `H(pk_r)` in revocation broadcasts and verifies `H(pk_peer) notin R_fp` against the ML-DSA-44 certified public key `pk_peer`, blocking **`1000/1000` (`100.0%`)** of revoked drones even when they rotate epoch pseudonyms `VID^(ep)`.

5. **`ATK-5` — Active Public-Key Substitution Gap in Game `G_4` & Unsound ProVerif Specification**:
   - **Problem in `YDK26`**: Game `G_4` replaces `(c_GS, K_sess)` with random strings under Decision-MLWE during active `Send` queries where the adversary chooses `pk_i^ep` or `c_GS`. In ProVerif Listings 2–6, `KyberShared(epk)` is a public deterministic function of `epk`, `KyberDecap(KyberEncap(epk), esk) = KyberShared(epk)` leaves `esk` unbound to `epk` (any secret key decapsulates any ciphertext!), `Q2` queries universal public `bitstring`, `Q4` logs `Ksess` in `GSCompletesAuth` vs `SK` in `DroneCompletesAuth`, and Listing 5 passes `siStored` and private `PUF` access directly to `GS`.
   - **Improvement in `SC-PQPUF`**: Proves disjunctive **triple-KEM (`K_0, K_1, K_2`) IND-CCA2 security** (`K_ms` remains indistinguishable from random whenever *at least one* of `{K_0, K_1, K_2}` is uncompromised) and mechanizes all `28` security, completeness, and attack theorems in zero-`sorry` **Lean 4.31.0**.

---

## What We Accomplished & Native C11 Benchmark Summary

| Metric / Fleet Configuration | Baseline `YDK26` (`arXiv:2611.30107v1`) | Proposed `SC-PQPUF` |
|---|---:|---:|
| Honest Noisy-Silicon Completeness (`2.4%` raw PUF BER) | `0 / 1,000` (`0.0%`) | `1,000 / 1,000` (`100.0%`) |
| Post-Spoof Honest Login Availability (`m = 1..32` active spoofs) | `0.0%` (`CC_i` desynchronized) | `100.0%` (stateless) |
| Persistent Drone Flash Storage | `15,776` bits (`1,972` B) | `15,232` bits (`1,904` B) |
| Core Per-Drone GS Registry Storage | `7,168` bits | `6,688` bits |
| Wireless PUF Challenge Bits Exposed | `128` bits (`Ch_i` leaked in 1 query) | `0` bits (chip-internal) |
| Native C11 Single-Core Drone–GS Handshake (`N = 1,024`) | N/A (unimplemented table est.) | `0.623 ± 0.009` ms (`3` msgs) |
| Native C11 Single-Core D2D Mutual Handshake (`N = 1,024`) | N/A (`Adv^AKE = 1.0` broken) | `0.654 ± 0.006` ms |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Zero-credential external D2D forgery, active MitM dual session-key recovery (`Adv^AKE = 1` refuting Theorem 1), Step-4 missing `(Ch_i, N_i)` deadlock, and `ATK-4` unlinkable-PID revocation bypass | `atk1a_zero_credential_d2d_forgery`, `atk1b_active_mitm_both_peers_accept`, `atk1b_active_mitm_recovers_both_session_keys`, `atk1b_ror_advantage_equals_one_refutes_theorem1`, `d2d_step4_missing_challenge_and_nonce`, `atk4_unlinkable_pid_evades_id_revocation_cache`, `d2d_responder_msg2_carries_zero_responder_secret` | [`D2DMitMAndPlaintextHashAttack.lean`](VerifiedSCPQPUF/D2DMitMAndPlaintextHashAttack.lean) |
| Involutive DCS XOR inversion, 1-query active GS-spoofing recovery of lifetime `Ch_i`, cross-session anonymity linkability, forged `HKDF(K_sess, "ACK")` acceptance, and permanent `CC_i` desynchronization DoS | `dcs_xor_involution`, `atk2_single_query_recovers_lifetime_enrollment_challenge`, `atk2_cross_session_anonymity_collapse`, `atk2_forged_gs_ack_accepted_by_drone`, `atk2_permanent_counter_desynchronization_dos`, `active_probe_exposes_all_subsequent_raw_puf_inputs`, `gs_msg2_lacks_origin_authentication` | [`UnauthenticatedGSSpoofAndDesync.lean`](VerifiedSCPQPUF/UnauthenticatedGSSpoofAndDesync.lean) |
| Cross-challenge PUF Hamming-distance capacity violation (`4t < 256`), syndrome coset-leader mismatch, GS missing-secret observational indistinguishability, and ProVerif unbound-`esk` / public `KyberShared` / `Q4` mismatch flaws | `bounded_distance_fe_capacity_violation`, `cross_challenge_syndrome_mismatch`, `complement_weight_sum_forces_above_half`, `atk3b_gs_missing_secret_observational_indistinguishability`, `atk5a_proverif_unbound_kem_equation_any_sk_decaps`, `atk5b_proverif_public_kybershared_breaks_q1`, `atk5c_proverif_q4_event_key_mismatch` | [`CrossChallengeFuzzyExtractorCollapse.lean`](VerifiedSCPQPUF/CrossChallengeFuzzyExtractorCollapse.lean) |
| `SC-PQPUF` same-challenge BCH syndrome completeness, disjunctive triple-KEM (`K_0, K_1, K_2`) combiner security (GS auth + PUF drone auth + PFS + KCI), stateless zero-desync envelopes, flash-capture safety, and `H(pk_r)` fingerprint revocation | `sc_pqpuf_same_challenge_fe_completeness`, `sc_pqpuf_triple_kem_combiner_security`, `sc_pqpuf_simultaneous_gs_auth_drone_auth_pfs_kci`, `sc_pqpuf_stateless_anonymity_zero_desync_dos`, `sc_pqpuf_zero_stored_sk_flash_capture_safety`, `sc_pqpuf_d2d_epoch_cert_blocks_mitm_and_revoked_peers`, `sc_pqpuf_storage_and_bandwidth_efficiency` | [`SplitKEMAuthenticatedPUFRepair.lean`](VerifiedSCPQPUF/SplitKEMAuthenticatedPUFRepair.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Eliminating Stored Secret-Key Blobs (`Seal_i`) Without Persistent RAM Exposure ([`SplitKEMAuthenticatedPUFRepair.lean`](VerifiedSCPQPUF/SplitKEMAuthenticatedPUFRepair.lean))**:
   - **Open Problem During Verification**: Storing a PUF-encrypted ML-KEM-512 private key `Seal_i` in drone flash still consumes non-volatile memory and creates a key-unsealing oracle surface if helper metadata is tampered with.
   - **Our Solution**: `SC-PQPUF` uses `s_i = FE.Rep(PUF_i(Ch_i), w_i)` directly as the deterministic seed `z_i = HKDF(s_i, "LT-KEM")` for `ML-KEM.KeyGen(z_i)` in volatile RAM and zeroizes `(s_i, z_i, sk_i)` immediately after decapsulation (`sc_pqpuf_zero_stored_sk_flash_capture_safety`), saving `544` bits of drone flash (`15,232 < 15,776` bits).
2. **Preventing Fujisaki–Okamoto Active Ciphertext Substitution in Triple-KEM Combiners (`sc_pqpuf_eval.c` & `SplitKEMAuthenticatedPUFRepair.lean`)**:
   - **Open Problem During Verification**: If an active GS-spoofer sends a malformed `c_0` or decapsulates `c_0` with an unrelated key, naive PKE decapsulation could leak partial key-mismatch timing or allow correlated inputs to `HKDF`.
   - **Our Solution**: `sc_pqpuf_eval.c` implements full FO implicit-rejection IND-CCA2 decapsulation (`SHA256(z || ct)` on re-encryption mismatch) and binds all three shared secrets `(K_0, K_1, K_2)` plus nonces `(N_i, N_GS)` inside `K_ms` (`sc_pqpuf_triple_kem_combiner_security`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedSCPQPUF/Audit/Axioms.lean`](VerifiedSCPQPUF/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedSCPQPUF/Audit/Axioms.lean
  ```
