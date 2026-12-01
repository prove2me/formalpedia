-- Prove2me | Theorems.hex_3e.hex_81.Thm_GreedyUniformity_mixedSpiderTunedOrder_le_two_mul_two_pow
-- name    : GreedyUniformity.mixedSpiderTunedOrder_le_two_mul_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:01.339037+00:00
-- url     : https://prove2.me/theorems/3e81ca03-cced-5e29-b9b8-2b605b33f8a9
-- title:
--   Greedy Uniformity: mixed Spider Tuned Order le two mul two pow
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Tuned Order le two mul two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L27-L32
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L27-L32

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderTunedOrder_le_two_mul_two_pow
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderTunedOrder k ≤ 2 * 2 ^ k := by sorry
