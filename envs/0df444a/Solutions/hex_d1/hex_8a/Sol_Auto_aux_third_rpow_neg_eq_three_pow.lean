-- Prove2me | solution 1 for Auto.aux_third_rpow_neg_eq_three_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:57.624292+00:00
-- url     : https://prove2.me/submissions/77d35dcb-265f-4a48-9c51-dd4c75389574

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
theorem _root_.solution (q : ℕ) :
    Real.rpow (1 / 3 : ℝ) (-((q + 1 : ℕ) : ℝ)) = (3 : ℝ) ^ (q + 1) := by
  change (1 / 3 : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) = (3 : ℝ) ^ (q + 1)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
end Auto
