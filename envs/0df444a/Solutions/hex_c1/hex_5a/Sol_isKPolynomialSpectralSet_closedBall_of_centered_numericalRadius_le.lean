-- Prove2me | solution 1 for isKPolynomialSpectralSet_closedBall_of_centered_numericalRadius_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:10:01.974346+00:00
-- url     : https://prove2.me/submissions/efa563fa-5436-4a85-afd8-9818ba06a04d

import Definitions.hex_d0.hex_86.Def_Operator_Crouzeix_NormalPolynomialBound
import Definitions.hex_9d.hex_cc.Def_Operator_Crouzeix_SpectralSetMonotone
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Definitions.hex_a4.hex_46.Def_Operator_Crouzeix_SpectralSetSuperset
import Theorems.hex_18.hex_05.Thm_isKPolynomialSpectralSet_closedBall_centered_numericalRadius
import Theorems.hex_97.hex_90.Thm_IsKPolynomialSpectralSet_mono_set
import Theorems.hex_76.hex_a5.Thm_IsPolynomialSpectralSet_mono_set


set_option autoImplicit false
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (c : ℂ) {R : ℝ}
    (hR : numericalRadius (A - c • 1) ≤ R) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2) (Metric.closedBall c R) :=
  (isKPolynomialSpectralSet_closedBall_centered_numericalRadius A c).mono_set
    (by positivity) (Metric.closedBall_subset_closedBall hR)
    (isCompact_closedBall c R)
