-- Prove2me | Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
-- name    : Auto.aux_scaledBracketBumpReal_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:50:17.788282+00:00
-- url     : https://prove2.me/theorems/2a60d9ee-348b-531f-8545-82f6e9680125
-- title:
--   Auto: aux scaled Bracket Bump Real neg
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   records evenness of scaled bracket profiles.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6929-L6932
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6929-L6932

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

theorem Auto.aux_scaledBracketBumpReal_neg (n s x : ℝ) :
    scaledBracketBumpReal n s (-x) = scaledBracketBumpReal n s x := by sorry
