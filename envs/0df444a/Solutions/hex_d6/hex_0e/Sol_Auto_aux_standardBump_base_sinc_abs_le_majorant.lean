-- Prove2me | solution 1 for Auto.aux_standardBump_base_sinc_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:31:00.128015+00:00
-- url     : https://prove2.me/submissions/4c785446-1666-4fbf-8d3f-4232c941b19b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9b.hex_d9.Thm_Auto_aux_intervalIndicatorFourier_eq_two_mul_sinc
public import Theorems.hex_f5.hex_27.Thm_Auto_aux_abs_sinc_mul_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 * (1 + |x|)⁻¹ := by
  rw [aux_intervalIndicatorFourier_eq_two_mul_sinc]
  have hphase : |Real.sinc ((3 * Real.pi / 2) * x)| ≤ 2 * (1 + |x|)⁻¹ := by
    apply aux_abs_sinc_mul_le_majorant
    · positivity
    · norm_num
    · nlinarith [Real.pi_gt_three]
  have harg : 2 * Real.pi * (3 / 4) * x = (3 * Real.pi / 2) * x := by ring
  rw [harg]
  calc
    |2 * (3 / 4) * Real.sinc ((3 * Real.pi / 2) * x)| =
        (3 / 2) * |Real.sinc ((3 * Real.pi / 2) * x)| := by
      rw [abs_mul, abs_mul]
      norm_num
    _ ≤ (3 / 2) * (2 * (1 + |x|)⁻¹) :=
      mul_le_mul_of_nonneg_left hphase (by norm_num)
    _ = 3 * (1 + |x|)⁻¹ := by ring
end Auto
