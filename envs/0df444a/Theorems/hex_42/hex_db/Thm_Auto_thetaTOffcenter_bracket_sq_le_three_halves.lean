-- Prove2me | Theorems.hex_42.hex_db.Thm_Auto_thetaTOffcenter_bracket_sq_le_three_halves
-- name    : Auto.thetaTOffcenter_bracket_sq_le_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:55.40968+00:00
-- url     : https://prove2.me/theorems/42dbfab5-7a5b-51d0-8f38-4f707334e1ab
-- title:
--   Auto: theta TOffcenter bracket sq le three halves
-- statement:
--   The Auto construction uses the theta TOffcenter bracket sq le three halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L291-L295
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L291-L295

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

theorem Auto.thetaTOffcenter_bracket_sq_le_three_halves (x : ℝ) :
    bracketBump x ^ 2 ≤ Real.rpow (bracketBump x) (3 / 2 : ℝ) := by sorry
