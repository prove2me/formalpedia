-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_one_three_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:47:15.777358+00:00
-- url     : https://prove2.me/submissions/e31a09a3-d332-41ae-b08e-357fba2adc5e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_gaussianBumpDecay 1 3 ≤ 576 := by
  have hpow16 : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one (by norm_num : (16 : ℝ) ≠ 0)]
    rw [← Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : Real.sqrt 76 ≤ 9 := by
    have hsquare : (Real.sqrt 76) ^ 2 = 76 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (76 : ℝ)]
  unfold C_gaussianBumpDecay
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  change (76 : ℝ) ^ (1 / 2 : ℝ) * (16 : ℝ) ^ (3 / 2 : ℝ) ≤ 576
  rw [show (76 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 76 by
    rw [Real.sqrt_eq_rpow], hpow16]
  nlinarith
end Auto
