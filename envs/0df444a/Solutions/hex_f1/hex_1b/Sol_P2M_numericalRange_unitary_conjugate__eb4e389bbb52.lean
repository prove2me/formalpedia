-- Prove2me | solution 1 for P2M_numericalRange_unitary_conjugate__eb4e389bbb52
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:09:36.583063+00:00
-- url     : https://prove2.me/submissions/7ce97c03-1f13-4313-80bc-01f0428a2c86

import Definitions.hex_9d.hex_8f.Def_Operator_NumericalRange_Adjoint
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_84.hex_20.Def_Operator_NumericalRange_RadiusAdjoint
import Theorems.hex_ba.hex_94.Thm_numericalRadius_adjoint
import Theorems.hex_ab.hex_84.Thm_numericalRange_unitary_conjugate
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
attribute [local simp] mem_numericalRange
attribute [local simp] numericalRadiusSeminorm_apply
attribute [local simp] numericalRadius_neg


attribute [local simp] numericalRadius_adjoint

set_option autoImplicit false
open Complex
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution (A U : E →L[ℂ] E)
    (hU : U ∈ unitary (E →L[ℂ] E)) :
    numericalRange (U * A * U†) = numericalRange A := by
  simpa only [adjoint_adjoint] using
    numericalRange_unitary_conjugate A (U†) (Unitary.star_mem hU)
