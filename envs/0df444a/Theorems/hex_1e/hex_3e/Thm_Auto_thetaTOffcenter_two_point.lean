-- Prove2me | Theorems.hex_1e.hex_3e.Thm_Auto_thetaTOffcenter_two_point
-- name    : Auto.thetaTOffcenter_two_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:28.90475+00:00
-- url     : https://prove2.me/theorems/1e3ec475-0475-45ec-9ab3-a67de701cc29
-- title:
--   Auto: theta TOffcenter two point
-- statement:
--   The Auto construction uses the theta TOffcenter two point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L469-L483
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L469-L483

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

theorem Auto.thetaTOffcenter_two_point (a b : ℝ) :
    bracketBump a ^ 2 * bracketBump b ^ 2 ≤
      2 * bracketBump (a - b) ^ 2 * (bracketBump a ^ 2 + bracketBump b ^ 2) := by sorry
