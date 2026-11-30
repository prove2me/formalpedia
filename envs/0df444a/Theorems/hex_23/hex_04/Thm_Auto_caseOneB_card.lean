-- Prove2me | Theorems.hex_23.hex_04.Thm_Auto_caseOneB_card
-- name    : Auto.caseOneB_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:54:36.4819+00:00
-- url     : https://prove2.me/theorems/23047132-3d7c-538f-aff2-3c50232c06b3
-- title:
--   Auto: case One B card
-- statement:
--   The Auto construction uses the case One B card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5346-L5347
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5346-L5347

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

theorem Auto.caseOneB_card : caseOneB.card ≤ C_gaussianDominationCombinedCard := by sorry
