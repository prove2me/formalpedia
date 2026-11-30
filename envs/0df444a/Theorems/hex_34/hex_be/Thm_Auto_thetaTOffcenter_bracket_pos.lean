-- Prove2me | Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos
-- name    : Auto.thetaTOffcenter_bracket_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:02.913701+00:00
-- url     : https://prove2.me/theorems/34bec59f-6b06-5d28-85bb-68c48ea31e69
-- title:
--   Auto: theta TOffcenter bracket pos
-- statement:
--   The Auto construction uses the theta TOffcenter bracket pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L283-L285
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L283-L285

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.thetaTOffcenter_bracket_pos (x : ℝ) : 0 < bracketBump x := by sorry
