-- Prove2me | Theorems.hex_07.hex_10.Thm_Q798_OpenvX_from_setup_q806x
-- name    : Q798.OpenvX.from_setup_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:39.227734+00:00
-- url     : https://prove2.me/theorems/0710c0ac-dc86-5c35-be31-3399168f050f
-- title:
--   Q798.OpenvX.from_setup_q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.OpenvX`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec`):
--
--   ```lean
--   theorem from_setup_q806x {k : State → State}
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
--       {s : Bool → State} {B : BitVec 64}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
--       (hOs : OsslOk (kernelProgram k) HInv)
--       (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
--       (hpc : ∀ b, (X b).pc = 0x1005bd8#64) (h7 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length)
--       (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
--       (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
--       Reach k s X (FinQ HInv EInv env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q798.OpenvX.FinQ`, `Q798.OpenvX.GX` and `Q798.OpenvX.Hyp` (definitions bundle `Q806X000` of this split).
--
--   **Used by.** The proof of `Q798.OpenvX.ctx_openv_q806x` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

theorem from_setup_q806x {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005bd8#64) (h7 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    Reach k s X (FinQ HInv EInv env p s) := by
  sorry

end Q798.OpenvX
end
