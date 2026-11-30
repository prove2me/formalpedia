-- Prove2me | Theorems.hex_17.hex_7c.Thm_Auto_aux_scaledBracketBumpReal_le_of_abs_le_mul
-- name    : Auto.aux_scaledBracketBumpReal_le_of_abs_le_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:48.476797+00:00
-- url     : https://prove2.me/theorems/177c8d59-5e51-4533-a2d5-91f3cdbfa539
-- title:
--   Auto: aux scaled Bracket Bump Real le of abs le mul
-- statement:
--   Source label `Auto.bump_triangle`; auxiliary for
--    `bump_triangle`, comparing a
--   real-exponent bracket after a controlled change of scalar coordinate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7590-L7638
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7590-L7638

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

theorem Auto.aux_scaledBracketBumpReal_le_of_abs_le_mul (N : ℝ) {A T s u w : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hA : 0 < A)
    (hAT : A ≤ T) (hAinvT : A⁻¹ ≤ T) (h : |w| ≤ A * |u|) :
    scaledBracketBumpReal N s u ≤ Real.rpow T N * scaledBracketBumpReal N s w := by sorry
