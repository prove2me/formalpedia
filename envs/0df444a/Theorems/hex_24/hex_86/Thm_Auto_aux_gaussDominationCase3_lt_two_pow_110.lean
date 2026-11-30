-- Prove2me | Theorems.hex_24.hex_86.Thm_Auto_aux_gaussDominationCase3_lt_two_pow_110
-- name    : Auto.aux_gaussDominationCase3_lt_two_pow_110
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:52:47.740125+00:00
-- url     : https://prove2.me/theorems/24868d2e-2453-4221-a6fa-f16cb31815b5
-- title:
--   Auto: aux gauss Domination Case3 lt two pow 110
-- statement:
--   The Auto construction uses the aux gauss Domination Case3 lt two pow 110 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2578-L2616
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2578-L2616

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

theorem Auto.aux_gaussDominationCase3_lt_two_pow_110 :
    C_gaussDominationCase3 < (2 : ℝ) ^ (110 : ℕ) := by sorry
