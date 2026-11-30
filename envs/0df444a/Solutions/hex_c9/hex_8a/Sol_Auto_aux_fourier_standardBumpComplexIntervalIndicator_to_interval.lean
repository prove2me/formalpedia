-- Prove2me | solution 1 for Auto.aux_fourier_standardBumpComplexIntervalIndicator_to_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:50.284933+00:00
-- url     : https://prove2.me/submissions/a6dc21c4-e183-4300-8911-a06b7b1af6d6

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_2c.Thm_Auto_aux_standardBumpComplexIntervalIndicator_integrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r x : ℝ) (hr : 0 ≤ r) :
    𝓕 (aux_standardBumpComplexIntervalIndicator r) x =
      ∫ v : ℝ in -r..r,
        Complex.exp ((-2 * Real.pi * v * x : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, aux_standardBumpComplexIntervalIndicator_integrand,
    MeasureTheory.integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le]
  linarith
end Auto
