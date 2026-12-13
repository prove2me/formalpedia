-- Prove2me | Theorems.hex_1b.hex_06.Thm_Q791_SealAsm1_seal_asm1_chacha_q806s
-- name    : Q791.SealAsm1.seal_asm1_chacha_q806s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:21.444533+00:00
-- url     : https://prove2.me/theorems/1b06cdb6-24b2-562f-8908-b1311eccb23a
-- title:
--   Q791.SealAsm1.seal_asm1_chacha_q806s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.SealAsm1`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q789.SealErr2`):
--
--   ```lean
--   theorem seal_asm1_chacha_q806s {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
--       (hpc : ∀ b, (s b).pc = glueSealAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
--       (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
--       (hpre : ∀ b, Q789.SealPre HInv EInv env p (s b))
--       (hlow : LowEq p.sec (s false) (s true))
--       (htag : p.tagLen ≤ p.tag.2) (hnonce : p.nonce.2 = 12)
--       (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
--       (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
--       Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q789.SealErrQ` and `Q789.SealPre` (definitions bundle `Q806S000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

set_option maxHeartbeats 4000000 in
theorem seal_asm1_chacha_q806s {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q789.SealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (htag : p.tagLen ≤ p.tag.2) (hnonce : p.nonce.2 = 12)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  sorry

end Q791.SealAsm1
end
