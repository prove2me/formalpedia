-- Prove2me | Theorems.hex_27.hex_af.Thm_Auto_aux_caseTwo_scratch_integral_Ioi_scaledBracketBump_three
-- name    : Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBump_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:34:13.317231+00:00
-- url     : https://prove2.me/theorems/27afa424-d26b-5533-8050-88931dfb6ccc
-- title:
--   aux case Two: scratch integral Ioi scaled Bracket Bump three
-- statement:
--   The aux case Two construction uses the scratch integral Ioi scaled Bracket Bump three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8000-L8005
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8000-L8005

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

theorem Auto.aux_caseTwo.scratch_integral_Ioi_scaledBracketBump_three
    (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) :
    ∫ x : ℝ in Set.Ioi a, scaledBracketBump 3 s x =
      (1 / 2 : ℝ) * s * scaledBracketBump 2 s a := by sorry
