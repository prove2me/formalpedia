-- Prove2me | Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
-- name    : Auto.aux_integral_scaledBracketBumpReal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:09.782131+00:00
-- url     : https://prove2.me/theorems/0465f3a3-a89d-51fb-9ce5-c0ad4ee32cfa
-- title:
--   Auto: aux integral scaled Bracket Bump Real eq
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   computes the mass of a translated and scaled bracket profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6719-L6729
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6719-L6729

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

theorem Auto.aux_integral_scaledBracketBumpReal_eq (n s a : ℝ) (hn : 1 < n) (hs : 0 < s) :
    ∫ x : ℝ, scaledBracketBumpReal n s (a - x) = 2 / (n - 1) := by sorry
