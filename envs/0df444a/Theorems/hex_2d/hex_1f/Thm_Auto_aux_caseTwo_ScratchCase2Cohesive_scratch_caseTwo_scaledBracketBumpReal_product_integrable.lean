-- Prove2me | Theorems.hex_2d.hex_1f.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBumpReal_product_integrable
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_scaledBracketBumpReal_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:08:00.785904+00:00
-- url     : https://prove2.me/theorems/2d1f056d-eeed-5783-b6c8-958ce4f97aa0
-- title:
--   Scratch Case2 Cohesive: scratch case Two scaled Bracket Bump Real product integrable
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two scaled Bracket Bump Real product integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10671-L10707
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10671-L10707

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_scaledBracketBumpReal_product_integrable
    (n0 n1 s0 s1 x0 x1 : ℝ) (hn0 : 1 < n0) (hn1 : 0 ≤ n1)
    (hs0 : 0 < s0) (hs1 : 0 < s1) :
    Integrable (fun p : ℝ => scaledBracketBumpReal n0 s0 (x0 - p) *
      scaledBracketBumpReal n1 s1 (x1 - p)) := by sorry
