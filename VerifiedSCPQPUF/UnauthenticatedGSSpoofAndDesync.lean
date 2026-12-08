import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Active GS-Spoofing Challenge Extraction, Anonymity Linkability & Counter Desync DoS (`ATK-2`)

Mechanizes the active Drone–GS cryptanalysis of `arXiv:2611.30107v1` (Section IV-C & Listing 4):
1. Msg 1 sends `{PID_i^{(t)}, pk_i^{ep}}` in plaintext and Msg 2 `{c_GS, N_GS}` lacks any GS
   signature or MAC.
2. Any active Dolev-Yao attacker encapsulates `(K_sess^*, c_GS^*)` to `pk_i^{ep}`, receives
   `C'_i = Ch_i ⊕ Mask_i^*` in Msg 3, and recovers the lifetime enrollment challenge `Ch_i` in
   a single query (`100%` DCS bypass).
3. Repeating the 1-query probe links arbitrary sessions of `D_i` across refreshed `PID_i^{(t)}`,
   while forging `encAck` under `HKDF2(K_sess^*, "ACK")` increments `CC_i` on `D_i` and causes
   permanent counter desynchronization DoS against the genuine Ground Station.
-/

namespace VerifiedSCPQPUF.UnauthenticatedGSSpoofAndDesync

/-- Length-`n` binary challenge/mask bit-vector. -/
abbrev BitVecN (n : ℕ) := Fin n → Bool

/-- Bitwise XOR on `BitVecN n`. -/
def bxor {n : ℕ} (u v : BitVecN n) : BitVecN n :=
  fun k => xor (u k) (v k)

/-- **Theorem 1 (Exact Involutive Inversion of DCS Bitwise XOR)**:
    For every enrollment challenge `ch` and DCS mask `mask`, `(ch ⊕ mask) ⊕ mask = ch`. -/
theorem dcs_xor_involution {n : ℕ} (ch mask : BitVecN n) :
    bxor (bxor ch mask) mask = ch := by
  funext k
  dsimp [bxor]
  cases ch k <;> cases mask k <;> rfl

/-- Drone `D_i`'s scrambled DCS output in Msg 3 (Section IV-C Step 4, lines 579–587):
    `C'_i = Ch_i ⊕ H(HKDF(K_sess, "DCS") || N_GS)`. -/
def droneMsg3ScrambledChallenge {n : ℕ} {K N : Type}
    (dcsMask : K → N → BitVecN n) (chI : BitVecN n) (kSess : K) (nGS : N) : BitVecN n :=
  bxor chI (dcsMask kSess nGS)

/-- Active GS-spoofing attacker's 1-query challenge extractor upon receiving `cPrime` in Msg 3. -/
def spoofGSExtractChallenge {n : ℕ} {K N : Type}
    (dcsMask : K → N → BitVecN n) (cPrime : BitVecN n) (kSessAdv : K) (nGSAdv : N) : BitVecN n :=
  bxor cPrime (dcsMask kSessAdv nGSAdv)

/-- **Theorem 2 (`ATK-2a` — Single-Query Lifetime Enrollment Challenge Recovery)**:
    When an active attacker encapsulates `kSessAdv` to `D_i`'s broadcast `pk_i^{ep}` and sends
    `{cGSAdv, nGSAdv}` in Msg 2, `spoofGSExtractChallenge` recovers `chI` exactly in 1 query. -/
theorem atk2_single_query_recovers_lifetime_enrollment_challenge
    {n : ℕ} {K N : Type}
    (dcsMask : K → N → BitVecN n) (chI : BitVecN n) (kSessAdv : K) (nGSAdv : N) :
    let cPrime := droneMsg3ScrambledChallenge dcsMask chI kSessAdv nGSAdv
    spoofGSExtractChallenge dcsMask cPrime kSessAdv nGSAdv = chI := by
  dsimp [droneMsg3ScrambledChallenge, spoofGSExtractChallenge]
  exact dcs_xor_involution chI (dcsMask kSessAdv nGSAdv)

/-- **Theorem 3 (`ATK-2b` — Cross-Session Anonymity & Unlinkability Collapse)**:
    Across any two sessions `(k1, n1)` and `(k2, n2)` (regardless of refreshed counters `cc1 ≠ cc2`
    and distinct `PID_i^{(t1)} ≠ PID_i^{(t2)}`), the extracted challenges are identical (`= chI`),
    whereas any distinct drone `D_j` (`chJ ≠ chI`) yields a distinct value (`chI ≠ chJ`). -/
theorem atk2_cross_session_anonymity_collapse
    {n : ℕ} {K N P : Type}
    (dcsMask : K → N → BitVecN n)
    (chI chJ : BitVecN n) (hDistinctDrones : chI ≠ chJ)
    (pid1 pid2 : P) (hRefreshedPID : pid1 ≠ pid2)
    (k1 k2 : K) (n1 n2 : N) :
    pid1 ≠ pid2 ∧
    spoofGSExtractChallenge dcsMask (droneMsg3ScrambledChallenge dcsMask chI k1 n1) k1 n1 =
      spoofGSExtractChallenge dcsMask (droneMsg3ScrambledChallenge dcsMask chI k2 n2) k2 n2 ∧
    spoofGSExtractChallenge dcsMask (droneMsg3ScrambledChallenge dcsMask chI k1 n1) k1 n1 ≠
      spoofGSExtractChallenge dcsMask (droneMsg3ScrambledChallenge dcsMask chJ k2 n2) k2 n2 := by
  refine ⟨hRefreshedPID, ?_, ?_⟩
  · rw [atk2_single_query_recovers_lifetime_enrollment_challenge,
        atk2_single_query_recovers_lifetime_enrollment_challenge]
  · rw [atk2_single_query_recovers_lifetime_enrollment_challenge,
        atk2_single_query_recovers_lifetime_enrollment_challenge]
    exact hDistinctDrones

/-- Drone `D_i` Msg 4 acknowledgment check and counter update from Listing 4 (lines 1617–1623)
    and Section IV-C Step 6 (line 609): derives `ackKey = hkdfAck kSess` (independent of `s_i` and
    `sk_GS`!), checks AEAD tag, and increments `CC_i <- CC_i + 1`. -/
def droneProcessMsg4 {K Tag : Type} [DecidableEq Tag]
    (hkdfAck : K → K) (aeadTag : K → Tag)
    (kSess : K) (ccI : ℕ) (encAckTag : Tag) : Bool × ℕ :=
  if encAckTag = aeadTag (hkdfAck kSess) then (true, ccI + 1) else (false, ccI)

/-- **Theorem 4 (`ATK-2c` — Forged Ground-Station Acknowledgment Accepted by Drone)**:
    Because `ackKey = hkdfAck kSess` depends solely on `kSess`, the active GS-spoofer holding
    `kSessAdv` forges `encAckTag = aeadTag (hkdfAck kSessAdv)` so `D_i` accepts the fake GS
    (`= true`) and increments its persistent counter to `ccI + 1`. -/
theorem atk2_forged_gs_ack_accepted_by_drone
    {K Tag : Type} [DecidableEq Tag]
    (hkdfAck : K → K) (aeadTag : K → Tag) (kSessAdv : K) (ccI : ℕ) :
    droneProcessMsg4 hkdfAck aeadTag kSessAdv ccI (aeadTag (hkdfAck kSessAdv)) =
      (true, ccI + 1) := by
  simp [droneProcessMsg4]

/-- **Theorem 5 (`ATK-2d` — Permanent Counter Desynchronization DoS Against Genuine GS)**:
    Once a single spoofed Msg 4 advances the drone counter to `ccGS + 1` (or `ccGS + 1 + delta`
    after `delta` subsequent increments) while the genuine GS remains at `ccGS`, every future
    honest `PID_i = pseudoID idI (ccGS + 1 + delta)` fails to match GS's expected `pseudoID idI ccGS`
    whenever `pseudoID idI` is injective in the counter. -/
theorem atk2_permanent_counter_desynchronization_dos
    {ID P : Type}
    (pseudoID : ID → ℕ → P) (idI : ID)
    (hInj : Function.Injective (pseudoID idI))
    (ccGS delta : ℕ) :
    pseudoID idI (ccGS + 1 + delta) ≠ pseudoID idI ccGS := by
  intro hEq
  have hCnt : ccGS + 1 + delta = ccGS := hInj hEq
  omega

/-- **Theorem 6 (Post-Extraction Complete De-Obfuscation of All Future DCS Challenges)**:
    Once `chI` is extracted in a single active probe, for every subsequent session `(k_m, n_m)`
    where `k_m` is known to the active responder, the exact raw input `cPrime_m` evaluated by
    `PUF_i` is deterministically known as `bxor chI (dcsMask k_m n_m)`. -/
theorem active_probe_exposes_all_subsequent_raw_puf_inputs
    {n : ℕ} {K N : Type}
    (dcsMask : K → N → BitVecN n) (chI : BitVecN n)
    (kProbe : K) (nProbe : N) (kNext : K) (nNext : N) :
    let chRecovered := spoofGSExtractChallenge dcsMask
      (droneMsg3ScrambledChallenge dcsMask chI kProbe nProbe) kProbe nProbe
    bxor chRecovered (dcsMask kNext nNext) =
      droneMsg3ScrambledChallenge dcsMask chI kNext nNext := by
  dsimp
  rw [atk2_single_query_recovers_lifetime_enrollment_challenge]
  rfl

/-- **Theorem 7 (GS Msg 2 `{c_GS, N_GS}` Carries Zero Dependence on GS Long-Term Secret `sk_GS`)**:
    In Section IV-C Step 2 (lines 565–570), `(c_GS, N_GS)` is computed solely from `pk_i^{ep}`,
    encapsulation randomness `rEnc`, and `N_GS`, remaining invariant under replacing `sk_GS`. -/
theorem gs_msg2_lacks_origin_authentication
    {SKGS PK Coin CT N : Type}
    (skGS_1 skGS_2 : SKGS) (hNe : skGS_1 ≠ skGS_2)
    (encap : PK → Coin → CT) (pkEph : PK) (rEnc : Coin) (nGS : N) :
    skGS_1 ≠ skGS_2 ∧
    (fun (_ : SKGS) => (encap pkEph rEnc, nGS)) skGS_1 =
    (fun (_ : SKGS) => (encap pkEph rEnc, nGS)) skGS_2 :=
  ⟨hNe, rfl⟩

end VerifiedSCPQPUF.UnauthenticatedGSSpoofAndDesync
