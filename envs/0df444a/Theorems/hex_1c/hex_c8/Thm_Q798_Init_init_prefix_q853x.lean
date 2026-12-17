-- Prove2me | Theorems.hex_1c.hex_c8.Thm_Q798_Init_init_prefix_q853x
-- name    : Q798.Init.init_prefix_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:14:35.036685+00:00
-- url     : https://prove2.me/theorems/1cc8a410-d47a-5eff-b9fb-230ac15b2074
-- title:
--   Q798.Init.init_prefix_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx`):
--
--   ```lean
--   theorem init_prefix_q853x {k : State → State}
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv)
--       {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
--       (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
--       (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
--       (hpre : ∀ b, InitPre HInv EInv env p (pair s₁ s₂ b))
--       (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
--       (hk32 : p.key.2 = 32)
--       (h : ∀ U, MethodIn p (pair s₁ s₂) U → Reach k (pair s₁ s₂) U Q) :
--       Reach k (pair s₁ s₂) (pair s₁ s₂) Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Reach`, `Q791.Ctx.pair`, `Q798.Init.InitPre` and `Q798.Init.MethodIn` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proof of `Q798.Init.ctx_init_q853x` of this split imports it.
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

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem init_prefix_q853x {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, InitPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hk32 : p.key.2 = 32)
    (h : ∀ U, MethodIn p (pair s₁ s₂) U → Reach k (pair s₁ s₂) U Q) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) Q := by
  sorry

end Q798.Init
end
