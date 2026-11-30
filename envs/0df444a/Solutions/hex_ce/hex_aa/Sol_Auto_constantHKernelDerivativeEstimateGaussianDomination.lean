-- Prove2me | solution 1 for Auto.constantHKernelDerivativeEstimateGaussianDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:29.969339+00:00
-- url     : https://prove2.me/submissions/5b0fd028-71c9-4475-a4d1-77e848dc9bbc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_5a.hex_58.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two
public import Theorems.hex_ca.hex_9e.Thm_Auto_aux_constantDiagonalSquareRoot_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    C_hKernelDerivativeEstimateGaussianDomination < 2 ^ 30 := by
  have hgaussian0 : C_gaussianBumpDecay 0 2 = 12 := by
    norm_num [C_gaussianBumpDecay]
  have hgaussian1 : C_gaussianBumpDecay 1 2 = 24 * Real.sqrt 19 := by
    norm_num [C_gaussianBumpDecay, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [← Real.sqrt_eq_rpow]
    rw [show (76 : ℝ) = 4 * 19 by norm_num, Real.sqrt_mul (by norm_num)]
    have hsqrt19 : (19 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 19 := by
      rw [← Real.sqrt_eq_rpow]
    rw [hsqrt19]
    norm_num
    ring
  rw [C_hKernelDerivativeEstimateGaussianDomination,
    aux_constantDiagonalSquareRoot_two,
    aux_constantDerivativeDiagonalSquareRoot_two, hgaussian0, hgaussian1]
  have hsqrt2 : Real.sqrt (2 : ℝ) < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg (2 : ℝ)]
  have hsqrt19 : Real.sqrt (19 : ℝ) < 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19),
      Real.sqrt_nonneg (19 : ℝ)]
  have hproduct : Real.sqrt (2 : ℝ) * Real.sqrt 19 < 15 / 2 := by
    calc
      Real.sqrt (2 : ℝ) * Real.sqrt 19 < (3 / 2) * Real.sqrt 19 :=
        mul_lt_mul_of_pos_right hsqrt2 (Real.sqrt_pos.2 (by norm_num))
      _ < (3 / 2) * 5 := mul_lt_mul_of_pos_left hsqrt19 (by norm_num)
      _ = 15 / 2 := by norm_num
  nlinarith
end Auto
