-- Prove2me | Theorems.hex_48.hex_90.Thm_Auto_aux_caseTwo_scratch_integral_Ioi_scaledBracketBumpReal_three
-- name    : Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBumpReal_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:05.529701+00:00
-- url     : https://prove2.me/theorems/489077f0-e816-597c-99c0-9fc98f790769
-- title:
--   aux case Two: scratch integral Ioi scaled Bracket Bump Real three
-- statement:
--   The aux case Two construction uses the scratch integral Ioi scaled Bracket Bump Real three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7938-L7985
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7938-L7985

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBumpReal_three
    (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ x : ℝ in Set.Ioi a, scaledBracketBumpReal 3 s x =
      (1 / 2 : ℝ) * s * scaledBracketBumpReal 2 s a := by sorry
