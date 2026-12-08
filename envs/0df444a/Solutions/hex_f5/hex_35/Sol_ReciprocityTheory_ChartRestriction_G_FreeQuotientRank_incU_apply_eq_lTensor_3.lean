-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.incU_apply_eq_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:13.274389+00:00
-- url     : https://prove2.me/submissions/ea39ae7f-a51f-458a-a334-faf09af1cf9f

import Definitions.hex_c6.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FiniteDetectStatement
import Definitions.hex_78.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_FiniteDimensionalBaseSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
open TensorProduct
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
theorem solution (F : Type*) [Field F] [Algebra K F] (U : Submodule K V)
    (y : F ⊗[K] U) : incU F U y = LinearMap.lTensor F U.subtype y := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold incU; try unfold LinearMap.lTensor; try unfold U.subtype; first | rfl | ring | abel | norm_num | simp_all | grind)
