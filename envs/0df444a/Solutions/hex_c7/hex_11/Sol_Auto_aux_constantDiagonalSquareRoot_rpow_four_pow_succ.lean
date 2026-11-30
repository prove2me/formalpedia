-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_rpow_four_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:23:20.898129+00:00
-- url     : https://prove2.me/submissions/2b84aabe-3b22-4fa6-ae78-c59039a423fe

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
theorem _root_.solution (N : ℕ) :
    ((4 : ℝ) ^ (N + 1)) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ (N * (N + 1)) := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
  rw [← Real.rpow_natCast]
  conv_lhs => rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  conv_rhs => rw [← Real.rpow_natCast]
  congr 1
  norm_num
  ring
end Auto
