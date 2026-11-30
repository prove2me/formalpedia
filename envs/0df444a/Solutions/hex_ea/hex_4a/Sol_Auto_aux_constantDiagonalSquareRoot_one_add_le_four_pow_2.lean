-- Prove2me | solution 2 for Auto.aux_constantDiagonalSquareRoot_one_add_le_four_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:14.190127+00:00
-- url     : https://prove2.me/submissions/34dacbd3-cb74-4563-a647-b015a03fd662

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
    ((N + 1 : ℕ) : ℝ) ≤ 4 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      norm_num [Nat.cast_add, Nat.cast_one] at ih ⊢
      rw [pow_succ]
      have hpow : 1 ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      nlinarith
end Auto
