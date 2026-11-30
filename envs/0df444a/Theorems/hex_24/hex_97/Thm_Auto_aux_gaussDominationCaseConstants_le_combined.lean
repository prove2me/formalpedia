-- Prove2me | Theorems.hex_24.hex_97.Thm_Auto_aux_gaussDominationCaseConstants_le_combined
-- name    : Auto.aux_gaussDominationCaseConstants_le_combined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:45.648025+00:00
-- url     : https://prove2.me/theorems/24975917-9628-552d-8575-56404e05c107
-- title:
--   Auto: aux gauss Domination Case Constants le combined
-- statement:
--   The three case constants are all bounded by the common domination constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2619-L2629
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2619-L2629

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

theorem Auto.aux_gaussDominationCaseConstants_le_combined :
    max C_gaussDominationCase1 (max C_gaussDominationCase2 C_gaussDominationCase3) ≤
      C_gaussianDominationCombined := by sorry
