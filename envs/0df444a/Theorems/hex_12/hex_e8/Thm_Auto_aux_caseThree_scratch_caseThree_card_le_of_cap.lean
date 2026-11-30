-- Prove2me | Theorems.hex_12.hex_e8.Thm_Auto_aux_caseThree_scratch_caseThree_card_le_of_cap
-- name    : Auto.aux_caseThree.scratch_caseThree_card_le_of_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:03:20.751805+00:00
-- url     : https://prove2.me/theorems/12e8eafb-b771-5f76-9c29-b6c3a1f9315e
-- title:
--   aux case Three: scratch case Three card le of cap
-- statement:
--   The aux case Three construction uses the scratch case Three card le of cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14070-L14073
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14070-L14073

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_card_le_of_cap
    (hcap : 36 ≤ C_gaussianDominationCombinedCard) :
    scratch_caseThreeB.card ≤ C_gaussianDominationCombinedCard := by sorry
