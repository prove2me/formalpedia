-- Prove2me | solution 1 for Auto.aux_secondGaussian_tail_closed_le_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:02:12.922367+00:00
-- url     : https://prove2.me/submissions/ab227548-25b4-40bb-a16d-3d8b27fe4b66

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
theorem _root_.solution (x : ℝ) :
    (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) ≤ 4 := by
  by_cases h : (1 / 2 : ℝ) ≤ |x|
  · rw [if_pos h, Real.rpow_neg (abs_nonneg x) (2 : ℝ)]
    have hx : 0 < |x| := by linarith
    have hsq : 1 ≤ 4 * |x| ^ 2 := by nlinarith
    have hpow : |x| ^ (2 : ℝ) = |x| ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hx)]
    nlinarith
  · rw [if_neg h]
    norm_num
end Auto
