-- Prove2me | solution 1 for isUnit_smul_one_sub_of_numericalRadius_lt_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:25:55.029651+00:00
-- url     : https://prove2.me/submissions/8d04662e-44b7-4c47-9514-5f9032132952

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_61.hex_2e.Def_Operator_SpectralSet_SpectrumInNR
import Definitions.hex_8b.hex_6d.Def_Operator_NumericalRange_RadiusSpectrum
import Theorems.hex_7c.hex_14.Thm_norm_le_numericalRadius_of_mem_spectrum
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_50.hex_fe.Thm_numericalRange_scalar
import Theorems.hex_fb.hex_77.Thm_numericalRange_zero
attribute [local simp] mem_numericalRange
attribute [local simp] numericalRadiusSeminorm_apply
attribute [local simp] numericalRadius_neg
attribute [local simp] numericalRange_scalar
attribute [local simp] numericalRange_zero



set_option autoImplicit false
open Set
open scoped ENNReal InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) {z : ℂ} (hz : numericalRadius A < ‖z‖) :
    IsUnit (z • (1 : E →L[ℂ] E) - A) := by
  have hnot : z ∉ spectrum ℂ A := by
    intro hzs
    exact hz.not_ge (norm_le_numericalRadius_of_mem_spectrum A hzs)
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.mp hnot)
