-- Prove2me | Theorems.hex_24.hex_bc.Thm_Auto_aux_caseOne_scaledBracketBumpReal_simul_rescale
-- name    : Auto.aux_caseOne_scaledBracketBumpReal_simul_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:07.08336+00:00
-- url     : https://prove2.me/theorems/24bca568-ec42-54e4-b0b6-e0c501d5b4df
-- title:
--   Auto: aux case One scaled Bracket Bump Real simul rescale
-- statement:
--   Exact simultaneous rescaling of a real-exponent bracket bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3110-L3122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3110-L3122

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

theorem Auto.aux_caseOne_scaledBracketBumpReal_simul_rescale (N c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBumpReal N (c * s) (c * x) = scaledBracketBumpReal N s x := by sorry
