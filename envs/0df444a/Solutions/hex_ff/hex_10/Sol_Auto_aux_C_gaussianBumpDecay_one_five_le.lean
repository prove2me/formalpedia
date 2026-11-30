-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_one_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:06:30.906206+00:00
-- url     : https://prove2.me/submissions/61cca8a6-7a8d-496c-8deb-73af3e9c5526

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3b.hex_52.Thm_Auto_aux_rpow_twentyFour_five_halves_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussianBumpDecay 1 5 ≤ 25920 := by
  have hsqrt : Real.sqrt 76 ≤ 9 := by
    have hsquare : (Real.sqrt 76) ^ 2 = 76 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (76 : ℝ)]
  unfold C_gaussianBumpDecay
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
  change Real.rpow 76 (1 / 2 : ℝ) * Real.rpow 24 (5 / 2 : ℝ) ≤ 25920
  rw [show Real.rpow 76 (1 / 2 : ℝ) = Real.sqrt 76 by
    exact (Real.sqrt_eq_rpow 76).symm]
  calc
    Real.sqrt 76 * Real.rpow 24 (5 / 2 : ℝ) ≤ 9 * 2880 := by
      exact mul_le_mul hsqrt aux_rpow_twentyFour_five_halves_le
        (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    _ = 25920 := by norm_num
end Auto
