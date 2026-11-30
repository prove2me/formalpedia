-- Prove2me | Theorems.hex_15.hex_75.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_sum_fin5
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_sum_fin5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:22:55.938579+00:00
-- url     : https://prove2.me/theorems/1575575f-6f82-5b7d-b393-26834d9f8af2
-- title:
--   Scratch Case2 Cohesive: scratch case Two sum fin5
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two sum fin5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10972-L10975
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10972-L10975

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_sum_fin5 (f : Fin 5 → ℝ) :
    (∑ r : Fin 5, f r) = f 0 + f 1 + f 2 + f 3 + f 4 := by sorry
