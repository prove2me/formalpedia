-- Prove2me | Theorems.hex_3b.hex_9d.Thm_Q798_Init_ctx_initDir_q853x
-- name    : Q798.Init.ctx_initDir_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:14:54.790915+00:00
-- url     : https://prove2.me/theorems/3b9d5398-900f-57ae-b34a-f056bfe3b806
-- title:
--   Q798.Init.ctx_initDir_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx`):
--
--   ```lean
--   theorem ctx_initDir_q853x {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv) :
--       ∀ env, CtCallOut (kernelProgram k) ctxInitDirAddr
--       (fun p s => ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64 ∧ p.k2 ≤ 1)
--       (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (initDirShape p) (fun _ => False) s₀)
--       (fun p w s₀ s =>
--         let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
--         ApiPost HInv EInv env p (initDirShape p) [] w s₀ s ∧ retInt s = boolInt ok ∧
--         (ok = true → Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
--   ```
--
--   **Definitions.** The statement is written with `Q791.Ctx.CInv` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000

section

open Arm64 ChachaPolyCt

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem ctx_initDir_q853x {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxInitDirAddr
    (fun p s => ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64 ∧ p.k2 ≤ 1)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (initDirShape p) (fun _ => False) s₀)
    (fun p w s₀ s =>
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      ApiPost HInv EInv env p (initDirShape p) [] w s₀ s ∧ retInt s = boolInt ok ∧
      (ok = true → Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
:= by
  sorry

end Q798.Init
end
