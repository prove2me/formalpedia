-- Prove2me | Theorems.hex_01.hex_33.Thm_Q798_Init_ctx_free_q806x
-- name    : Q798.Init.ctx_free_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:38.43688+00:00
-- url     : https://prove2.me/theorems/013363c3-52f1-5e37-b5fa-86c0e7da2de3
-- title:
--   Q798.Init.ctx_free_q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx`):
--
--   ```lean
--   theorem ctx_free_q806x {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (hOs : OsslOk (kernelProgram k) HInv) :
--       ∀ env, CtCall (kernelProgram k) ctxFreeAddr
--       (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧
--         OsslBlock p.L p.idx s p.q ctxSize ∧ (p.q - 8#64, ctxSize + 8) ∉ p.O ∧
--         (∀ a, OsslPrefix p.q a → ¬ p.sec.mem a) ∧
--         ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
--       (fun p => p.sec)
--       (fun p s₀ _ => (apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀).minusMem
--         (InRange (p.q - 8#64) (ctxSize + 8)))
--       (fun p s₀ s =>
--         HeapCallPost env p.L p.stackLo (InRange (p.q - 8#64) (ctxSize + 8)) (InRange (p.q - 8#64) (ctxSize + 8)) s₀ s ∧
--         HInv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund (ctxSize + 8))
--           (p.n + mapCountCost (ctxSize + 8)) (p.t + mapByteCost (ctxSize + 8)) s ∧
--         EInv env p.O p.Q s)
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

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 4000000 in
theorem ctx_free_q806x {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) :
    ∀ env, CtCall (kernelProgram k) ctxFreeAddr
    (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧
      OsslBlock p.L p.idx s p.q ctxSize ∧ (p.q - 8#64, ctxSize + 8) ∉ p.O ∧
      (∀ a, OsslPrefix p.q a → ¬ p.sec.mem a) ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec)
    (fun p s₀ _ => (apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀).minusMem
      (InRange (p.q - 8#64) (ctxSize + 8)))
    (fun p s₀ s =>
      HeapCallPost env p.L p.stackLo (InRange (p.q - 8#64) (ctxSize + 8)) (InRange (p.q - 8#64) (ctxSize + 8)) s₀ s ∧
      HInv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund (ctxSize + 8))
        (p.n + mapCountCost (ctxSize + 8)) (p.t + mapByteCost (ctxSize + 8)) s ∧
      EInv env p.O p.Q s)
:= by
  sorry

end Q798.Init
end
