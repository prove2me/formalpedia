-- Prove2me | Theorems.hex_14.hex_95.Thm_Auto_aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket
-- name    : Auto.aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:33.952628+00:00
-- url     : https://prove2.me/theorems/14956eeb-1b8b-4ecb-a470-10f5445224b1
-- title:
--   Auto: aux derivative Diagonal Square Root inv mul scaled Bracket Bump two le bracket
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this compares a large-scale quadratic bump to the
--   unscaled bracket bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8979-L8988
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8979-L8988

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

theorem Auto.aux_derivativeDiagonalSquareRoot_inv_mul_scaledBracketBump_two_le_bracket {t x : ℝ}
    (ht : 1 ≤ t) :
    t⁻¹ * scaledBracketBump 2 t x ≤ bracketBump x ^ 2 := by sorry
