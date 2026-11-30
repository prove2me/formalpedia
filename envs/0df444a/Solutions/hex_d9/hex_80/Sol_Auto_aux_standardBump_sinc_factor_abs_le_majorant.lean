-- Prove2me | solution 1 for Auto.aux_standardBump_sinc_factor_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:43:14.400132+00:00
-- url     : https://prove2.me/submissions/b9176c4d-50bf-4ac4-ac81-9ddf67cdf0ae

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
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
theorem _root_.solution (i : ℕ) (x : ℝ) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (i + 2) * (1 + |x|)⁻¹ := by
  have harg : (Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i =
      ((Real.pi / 4) * ((2 : ℝ)⁻¹) ^ i) * x := by ring
  rw [harg]
  apply aux_abs_sinc_mul_le_majorant
  · positivity
  · have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    nlinarith [show (4 : ℝ) ≤ 2 ^ (i + 2) by
      rw [pow_add]
      norm_num
      nlinarith]
  · have hpow : (2 : ℝ) ^ (i + 2) * ((Real.pi / 4) * ((2 : ℝ)⁻¹) ^ i) = Real.pi := by
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, pow_add]
      norm_num
      calc
        2 ^ i * 4 * (Real.pi / 4 * (1 / 2) ^ i) =
            Real.pi * (2 ^ i * (1 / 2) ^ i) := by ring
        _ = Real.pi := by rw [← mul_pow]; norm_num
    rw [hpow]
    linarith [Real.pi_gt_three]
end Auto
