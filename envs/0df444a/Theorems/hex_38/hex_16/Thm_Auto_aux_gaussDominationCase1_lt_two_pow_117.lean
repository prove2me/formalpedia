-- Prove2me | Theorems.hex_38.hex_16.Thm_Auto_aux_gaussDominationCase1_lt_two_pow_117
-- name    : Auto.aux_gaussDominationCase1_lt_two_pow_117
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:51:22.028551+00:00
-- url     : https://prove2.me/theorems/38161dfa-886e-56ae-98a5-04081b9d9f43
-- title:
--   Auto: aux gauss Domination Case1 lt two pow 117
-- statement:
--   The Auto construction uses the aux gauss Domination Case1 lt two pow 117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2455-L2536
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2455-L2536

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

theorem Auto.aux_gaussDominationCase1_lt_two_pow_117 :
    C_gaussDominationCase1 < (2 : ℝ) ^ (117 : ℕ) := by sorry
