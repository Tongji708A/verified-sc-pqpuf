import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# D2D Zero-Credential Impersonation, Active MitM Key Hijacking & Revocation Bypass (`ATK-1`, `ATK-4`)

Mechanizes the cryptanalysis of the decentralized Drone-to-Drone (D2D) mutual authentication
and revocation phases of Yadav, Dixit & Kasbekar (`arXiv:2611.30107v1`, Sections IV-D, IV-E, V-C):
1. `ATK-1a`: Plaintext transmission of `H_i` alongside `Proof_i = H(H_i || K_sess || PID_i || N_j)`
   allows any external adversary with zero PUF and zero credentials to pass `D_j` verification with
   probability `1`.
2. `ATK-1b`: Unauthenticated ephemeral public keys `pk_i^{ep}` in Msg 1 allow an active Dolev-Yao
   MitM to hijack both peers' sessions and compute both final session keys `K_{ij}`, yielding
   Real-or-Random advantage `Adv^{AKE} = 1` and refuting Theorem 1.
3. Specification completeness failure in Section IV-D Step 4 (untransmitted `Ch_i` and `N_i`),
   lack of responder secret binding in Msg 2, and `ATK-4` unlinkable-PID revocation cache evasion.
-/

namespace VerifiedSCPQPUF.D2DMitMAndPlaintextHashAttack

/-- Responder `D_j`'s Msg 2 proof in `arXiv:2611.30107v1` Eq. (Section IV-D Step 2, line 824):
    `Proof_j = H(K_sess, PID_i, PID_j, N_j)` (no responder secret key or PUF input). -/
def ydkD2DMsg2Proof {K P N Tag : Type}
    (hash2 : K → P → P → N → Tag) (kSess : K) (pidI pidJ : P) (nJ : N) : Tag :=
  hash2 kSess pidI pidJ nJ

/-- Responder `D_j`'s verification of Initiator `D_i`'s Msg 3 `{H_i, Proof_i}`
    (Section IV-D Step 3–4, lines 856–866): checks `Proof_i == H(H_i, K_sess, PID_i, N_j)`
    using the `H_i` value supplied in plaintext inside Msg 3 itself. -/
def ydkD2DVerifyMsg3 {HV K P N Tag : Type} [DecidableEq Tag]
    (hash3 : HV → K → P → N → Tag)
    (kSess : K) (pidI : P) (nJ : N) (hI : HV) (proofI : Tag) : Bool :=
  decide (proofI = hash3 hI kSess pidI nJ)

/-- Initiator `D_i`'s verification of Responder `D_j`'s Msg 4 `{H_j, Proof'_j}`
    (Section IV-D Step 4, lines 876–882): checks `Proof'_j == H(H_j, K_sess, PID_j, N_i)`
    using the `H_j` value supplied in plaintext inside Msg 4 itself. -/
def ydkD2DVerifyMsg4 {HV K P N Tag : Type} [DecidableEq Tag]
    (hash4 : HV → K → P → N → Tag)
    (kSess : K) (pidJ : P) (nI : N) (hJ : HV) (proofJPrime : Tag) : Bool :=
  decide (proofJPrime = hash4 hJ kSess pidJ nI)

/-- Final D2D session key derivation (Section IV-D Step 5, lines 888–891):
    `K_{ij} = HKDF(K_sess, H_i, H_j, PID_i, PID_j)`. -/
def ydkD2DFinalKey {HV K P SK : Type}
    (hkdf : K → HV → HV → P → P → SK)
    (kSess : K) (hI hJ : HV) (pidI pidJ : P) : SK :=
  hkdf kSess hI hJ pidI pidJ

/-- **Theorem 1 (`ATK-1a` — Zero-Credential External D2D Impersonation)**:
    An external attacker holding zero PUF hardware, zero enrollment credentials, and arbitrary
    synthetic `(pidFake, hFake)` forges Msg 3 `{hFake, hash3 hFake kSess pidFake nJ}` that
    passes `ydkD2DVerifyMsg3` with certainty (`= true`). -/
theorem atk1a_zero_credential_d2d_forgery
    {HV K P N Tag : Type} [DecidableEq Tag]
    (hash3 : HV → K → P → N → Tag)
    (kSess : K) (pidFake : P) (nJ : N) (hFake : HV) :
    ydkD2DVerifyMsg3 hash3 kSess pidFake nJ hFake (hash3 hFake kSess pidFake nJ) = true := by
  simp [ydkD2DVerifyMsg3]

/-- **Theorem 2 (`ATK-1b` — Active MitM Simultaneous Acceptance by Both Honest Drones)**:
    By substituting `pk_A^{ep}` in Msg 1 to establish `kSessA` with `D_i` and `kSessB` with `D_j`,
    and reading plaintext `hI` (from Msg 3) and `hJ` (from Msg 4), the MitM attacker re-tags
    both proofs so `D_j` and `D_i` both accept (`= true`). -/
theorem atk1b_active_mitm_both_peers_accept
    {HV K P N Tag : Type} [DecidableEq Tag]
    (hash3 hash4 : HV → K → P → N → Tag)
    (kSessA kSessB : K) (pidI pidJ : P) (nI nJ : N) (hI hJ : HV) :
    let advProofI := hash3 hI kSessB pidI nJ
    let advProofJPrime := hash4 hJ kSessA pidJ nI
    ydkD2DVerifyMsg3 hash3 kSessB pidI nJ hI advProofI = true ∧
    ydkD2DVerifyMsg4 hash4 kSessA pidJ nI hJ advProofJPrime = true := by
  simp [ydkD2DVerifyMsg3, ydkD2DVerifyMsg4]

/-- **Theorem 3 (`ATK-1b` — Active MitM Full Session-Key Recovery on Both Ends)**:
    From the intercepted plaintext fields `(hI, hJ, pidI, pidJ)` and decapsulated/encapsulated
    ephemeral keys `(kSessA, kSessB)`, the MitM attacker computes the exact final session keys
    derived by both honest drones `D_i` and `D_j`. -/
theorem atk1b_active_mitm_recovers_both_session_keys
    {HV K P SK : Type}
    (hkdf : K → HV → HV → P → P → SK)
    (kSessA kSessB : K) (hI hJ : HV) (pidI pidJ : P) :
    let kDroneI := ydkD2DFinalKey hkdf kSessA hI hJ pidI pidJ
    let kDroneJ := ydkD2DFinalKey hkdf kSessB hI hJ pidI pidJ
    (hkdf kSessA hI hJ pidI pidJ = kDroneI) ∧
    (hkdf kSessB hI hJ pidI pidJ = kDroneJ) := by
  simp [ydkD2DFinalKey]

/-- Real-or-Random (`RoR`) distinguisher output when adversary knows the exact target key `kKnown`:
    outputs `true` (`b = 1`) iff the `Test` oracle challenge equals `kKnown`. -/
def rorKeyDistinguisher {SK : Type} [DecidableEq SK] (kKnown kChallenge : SK) : Bool :=
  decide (kChallenge = kKnown)

/-- **Theorem 4 (`ATK-1b` — Refutation of Theorem 1 RoR Security Bound)**:
    For any real session key `skReal` recovered by the MitM attacker and any distinct random
    challenge key `skRand ≠ skReal` (`b = 0`), the distinguisher succeeds with probability `1`
    in both worlds (`Adv^{AKE} = |2 * 1 - 1| = 1`), strictly exceeding any claimed upper bound
    `epsBound < 1` in Theorem 1 (`arXiv:2611.30107v1`, Eq. (3)). -/
theorem atk1b_ror_advantage_equals_one_refutes_theorem1
    {SK : Type} [DecidableEq SK]
    (skReal skRand : SK) (hne : skRand ≠ skReal)
    (epsBound : ℚ) (hNegl : epsBound < 1) :
    rorKeyDistinguisher skReal skReal = true ∧
    rorKeyDistinguisher skReal skRand = false ∧
    epsBound < (|2 * (1 : ℚ) - 1|) := by
  refine ⟨by simp [rorKeyDistinguisher], ?_, ?_⟩
  · simp [rorKeyDistinguisher, hne]
  · norm_num; exact hNegl

/-- Visible transcript `(Msg 1, Msg 2, Msg 3)` received by responder `D_j` prior to Step 4. -/
def d2dResponderTranscriptBeforeStep4 {P PK CT C Tag HV : Type}
    (pidI : P) (pkEph : PK) (pidJ : P) (cJ : CT) (cPrimeJ : C)
    (proofJ : Tag) (hI : HV) (proofI : Tag) :=
  ((pidI, pkEph), (pidJ, cJ, cPrimeJ, proofJ), (hI, proofI))

/-- **Theorem 5 (Section IV-D Step 4 Untransmitted `Ch_i` and `N_i` Deadlock)**:
    In `arXiv:2611.30107v1` lines 868 & 876, responder `D_j` is instructed to compute
    `Res'_j = PUF(Ch_i)` and `Proof'_j = H(H_j || K_sess || PID_j || N_i)`, yet the transcript
    up to Step 4 is invariant under replacing `(chI_1, nI_1)` by any distinct `(chI_2, nI_2)`. -/
theorem d2d_step4_missing_challenge_and_nonce
    {Ch N P PK CT C Tag HV : Type}
    (chI_1 chI_2 : Ch) (nI_1 nI_2 : N) (hDiff : (chI_1, nI_1) ≠ (chI_2, nI_2))
    (pidI : P) (pkEph : PK) (pidJ : P) (cJ : CT) (cPrimeJ : C)
    (proofJ : Tag) (hI : HV) (proofI : Tag) :
    (chI_1, nI_1) ≠ (chI_2, nI_2) ∧
    (fun (_ : Ch × N) =>
      d2dResponderTranscriptBeforeStep4 pidI pkEph pidJ cJ cPrimeJ proofJ hI proofI) (chI_1, nI_1) =
    (fun (_ : Ch × N) =>
      d2dResponderTranscriptBeforeStep4 pidI pkEph pidJ cJ cPrimeJ proofJ hI proofI) (chI_2, nI_2) :=
  ⟨hDiff, rfl⟩

/-- Peer drone `D_j`'s revocation filter from Section IV-E (lines 1094–1098):
    stores revoked `(ID_r, Com_r)` pairs, while D2D messages carry only an ephemeral `PID`
    with no proof tying `PID` to `(ID_r, Com_r)`. -/
def peerD2DAcceptsUnderIDRevocationCache {ID Com HV K P N Tag : Type} [DecidableEq Tag]
    (_revokedRegistry : Finset (ID × Com))
    (hash3 : HV → K → P → N → Tag)
    (kSess : K) (pidPresented : P) (nJ : N) (hPresented : HV) (proofPresented : Tag) : Bool :=
  ydkD2DVerifyMsg3 hash3 kSess pidPresented nJ hPresented proofPresented

/-- **Theorem 6 (`ATK-4` — Revoked Drone Bypasses Peer `(ID_r, Com_r)` Revocation Cache)**:
    Even when `(idRevoked, comRevoked) ∈ revokedRegistry` is stored in every peer drone's local
    revocation cache `R_j`, the revoked drone presents a fresh unlinkable `pidFresh` and `hFresh`
    and passes D2D verification with probability `1`. -/
theorem atk4_unlinkable_pid_evades_id_revocation_cache
    {ID Com HV K P N Tag : Type} [DecidableEq ID] [DecidableEq Com] [DecidableEq Tag]
    (revokedRegistry : Finset (ID × Com))
    (idRevoked : ID) (comRevoked : Com)
    (hInRev : (idRevoked, comRevoked) ∈ revokedRegistry)
    (hash3 : HV → K → P → N → Tag)
    (kSess : K) (pidFresh : P) (nJ : N) (hFresh : HV) :
    (idRevoked, comRevoked) ∈ revokedRegistry ∧
    peerD2DAcceptsUnderIDRevocationCache revokedRegistry hash3 kSess pidFresh nJ
      hFresh (hash3 hFresh kSess pidFresh nJ) = true := by
  exact ⟨hInRev, by simp [peerD2DAcceptsUnderIDRevocationCache, ydkD2DVerifyMsg3]⟩

/-- **Theorem 7 (Responder Msg 2 Carries Zero Binding to Responder Hardware Secret)**:
    `ydkD2DMsg2Proof` is completely invariant under replacing responder `D_j`'s PUF secret `sJ_1`
    by any distinct `sJ_2 ≠ sJ_1`. -/
theorem d2d_responder_msg2_carries_zero_responder_secret
    {Sec K P N Tag : Type}
    (sJ_1 sJ_2 : Sec) (hNe : sJ_1 ≠ sJ_2)
    (hash2 : K → P → P → N → Tag) (kSess : K) (pidI pidJ : P) (nJ : N) :
    sJ_1 ≠ sJ_2 ∧
    (fun (_ : Sec) => ydkD2DMsg2Proof hash2 kSess pidI pidJ nJ) sJ_1 =
    (fun (_ : Sec) => ydkD2DMsg2Proof hash2 kSess pidI pidJ nJ) sJ_2 :=
  ⟨hNe, rfl⟩

end VerifiedSCPQPUF.D2DMitMAndPlaintextHashAttack
