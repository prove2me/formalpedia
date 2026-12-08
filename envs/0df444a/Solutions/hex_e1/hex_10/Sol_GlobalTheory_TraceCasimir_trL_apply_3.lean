-- Prove2me | solution 3 for GlobalTheory.TraceCasimir.trL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:33:55.504654+00:00
-- url     : https://prove2.me/submissions/5ab471f2-b3fc-46b3-a03b-e8e24514d58a

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
theorem solution (z : A) : trL z = LinearMap.trace ℤ A (LinearMap.mulLeft ℤ z) := by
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
  | (try unfold trL; try unfold LinearMap.trace; try unfold LinearMap.mulLeft; first | rfl | simp_all | ring | omega | grind | aesop)
