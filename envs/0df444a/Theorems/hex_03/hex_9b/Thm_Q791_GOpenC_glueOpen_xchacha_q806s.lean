-- Prove2me | Theorems.hex_03.hex_9b.Thm_Q791_GOpenC_glueOpen_xchacha_q806s
-- name    : Q791.GOpenC.glueOpen_xchacha_q806s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:34:48.665255+00:00
-- url     : https://prove2.me/theorems/039b37e9-14a8-5a20-81f4-313a2e541010
-- title:
--   Q791.GOpenC.glueOpen_xchacha_q806s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q791.GOpenC`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem glueOpen_xchacha_q806s {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (env : HeapEnv) :
--       CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
--       (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
--         glueOpenOk p s.mem = p.ok)
--       (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
--       (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
--         retInt s = boolInt p.ok)
--   ```
--
--   **Used by.** The proof of `ChachaPolyCt.glueOpenOk_of_heapOk_errOk` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk and ChachaPolyCt.glueOpenOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenC

theorem glueOpen_xchacha_q806s {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) :
    CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
    (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok) := by
  sorry

end Q791.GOpenC
end
