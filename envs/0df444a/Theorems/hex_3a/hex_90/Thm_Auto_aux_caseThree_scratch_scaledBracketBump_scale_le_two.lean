-- Prove2me | Theorems.hex_3a.hex_90.Thm_Auto_aux_caseThree_scratch_scaledBracketBump_scale_le_two
-- name    : Auto.aux_caseThree.scratch_scaledBracketBump_scale_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:28:51.968526+00:00
-- url     : https://prove2.me/theorems/3a90f501-a5fd-59ec-ad48-9d2cc697c8e1
-- title:
--   aux case Three: scratch scaled Bracket Bump scale le two
-- statement:
--   A scale enlargement by at most two costs at most two for quadratic bracket bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12159-L12193
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12159-L12193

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

theorem Auto.aux_caseThree.scratch_scaledBracketBump_scale_le_two {r s x : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) (hsr : s ≤ 2 * r) :
    scaledBracketBump 2 s x ≤ 2 * scaledBracketBump 2 r x := by sorry
