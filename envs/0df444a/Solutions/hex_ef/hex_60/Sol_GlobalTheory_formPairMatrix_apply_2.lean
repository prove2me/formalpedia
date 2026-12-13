-- Prove2me | solution 2 for GlobalTheory.formPairMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:40.232211+00:00
-- url     : https://prove2.me/submissions/a5d10fa1-3c3b-49a2-8ecb-612dca1b1cc5

import Mathlib
import Definitions.hex_49.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_FormPerpVectorMemOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Nat
open GlobalTheory
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {σ : R →+* R}
omit [Fintype ι] [DecidableEq ι]
theorem solution (h : M →ₗ[R] M →ₛₗ[σ] R) (e e' : ι → M) (a' a : ι) :
    formPairMatrix h e e' a' a = h (e' a') (e a) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold formPairMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
