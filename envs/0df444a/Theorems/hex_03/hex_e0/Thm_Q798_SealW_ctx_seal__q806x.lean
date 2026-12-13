-- Prove2me | Theorems.hex_03.hex_e0.Thm_Q798_SealW_ctx_seal__q806x
-- name    : Q798.SealW.ctx_seal__q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:22.157132+00:00
-- url     : https://prove2.me/theorems/03e03c7a-07cf-58ec-8bdd-99a9b90dc7fc
-- title:
--   Q798.SealW.ctx_seal__q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.SealW`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.Sealv`):
--
--   ```lean
--   theorem ctx_seal__q806x {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
--       ∀ env, CtCallOut (kernelProgram k) ctxSealAddr
--       (fun p s => ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
--         ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
--       (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealOpenShape p) (fun _ => False) s₀)
--       (fun p w s₀ s => ApiPost HInv EInv env p (sealOpenShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
--         ObjKept p.q s₀ s ∧
--         (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.out.2))
--   ```
--
--   **Definitions.** The statement is written with `Q791.Ctx.CInv` (definitions bundle `Q806X000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

theorem ctx_seal__q806x {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
    ∀ env, CtCallOut (kernelProgram k) ctxSealAddr
    (fun p s => ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealOpenShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.out.2))
:= by
  sorry

end Q798.SealW
end
