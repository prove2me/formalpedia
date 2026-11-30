-- Prove2me | Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le
-- name    : Auto.aux_scaledBracketBump_scale_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:58:19.871825+00:00
-- url     : https://prove2.me/theorems/17d797ec-4d15-4e4f-be89-e0cd66f4e3b7
-- title:
--   Auto: aux scaled Bracket Bump scale le
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this compares scaled bracket bumps at two comparable positive
--   scales.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8449-L8476
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8449-L8476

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

theorem Auto.aux_scaledBracketBump_scale_le (N : ℕ) {s t A x : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (hA : 0 ≤ A) (hAt : t ≤ A * s) :
    scaledBracketBump N s x ≤ A * scaledBracketBump N t x := by sorry
