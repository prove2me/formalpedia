-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.incU_apply_eq_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:54.094779+00:00
-- url     : https://prove2.me/submissions/6d03d12e-b6df-40ef-bfd3-294626e5864a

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
