-- Prove2me | Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
-- name    : Auto.aux_scaledBracketBump_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:29:00.462726+00:00
-- url     : https://prove2.me/theorems/2205aeb8-9b90-4f8d-ae55-f3534057b37c
-- title:
--   Auto: aux scaled Bracket Bump nonneg
-- statement:
--   Source label `Auto.bump_triangle`; auxiliary for
--    `bump_triangle`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6299-L6302
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6299-L6302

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

theorem Auto.aux_scaledBracketBump_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ scaledBracketBump N s x := by sorry
