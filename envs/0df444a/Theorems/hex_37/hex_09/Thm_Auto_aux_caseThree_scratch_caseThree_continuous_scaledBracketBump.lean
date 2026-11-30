-- Prove2me | Theorems.hex_37.hex_09.Thm_Auto_aux_caseThree_scratch_caseThree_continuous_scaledBracketBump
-- name    : Auto.aux_caseThree.scratch_caseThree_continuous_scaledBracketBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:23:18.823908+00:00
-- url     : https://prove2.me/theorems/37091fe4-db82-5e74-98bc-e769502606b7
-- title:
--   aux case Three: scratch case Three continuous scaled Bracket Bump
-- statement:
--   The aux case Three construction uses the scratch case Three continuous scaled Bracket Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12391-L12398
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12391-L12398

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

theorem Auto.aux_caseThree.scratch_caseThree_continuous_scaledBracketBump (N : ℕ) (s : ℝ) :
    Continuous (fun x : ℝ => scaledBracketBump N s x) := by sorry
