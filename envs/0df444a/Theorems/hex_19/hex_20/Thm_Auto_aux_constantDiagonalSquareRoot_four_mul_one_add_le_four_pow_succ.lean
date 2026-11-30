-- Prove2me | Theorems.hex_19.hex_20.Thm_Auto_aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ
-- name    : Auto.aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:05.69122+00:00
-- url     : https://prove2.me/theorems/1920f206-b080-478f-a952-11714ccfc925
-- title:
--   Auto: aux constant Diagonal Square Root four mul one add le four pow succ
-- statement:
--   For `constantDiagonalSquareRoot`, this upgrades the elementary power-of-four
--   bound to the Gaussian base appearing in the defining constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9789-L9795
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9789-L9795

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

theorem Auto.aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ (N : ℕ) :
    4 * ((N + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (N + 1) := by sorry
