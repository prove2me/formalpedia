-- Prove2me | Theorems.hex_39.hex_ed.Thm_GreedyUniformity_inv_two_pow_sq_le_four_div_order_sq
-- name    : GreedyUniformity.inv_two_pow_sq_le_four_div_order_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:01.568884+00:00
-- url     : https://prove2.me/theorems/39edb445-a73f-59ae-a0a3-bff51973a184
-- title:
--   Greedy Uniformity: inv two pow sq le four div order sq
-- statement:
--   The Greedy Uniformity construction uses the inv two pow sq le four div order sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L66-L90
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L66-L90

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.inv_two_pow_sq_le_four_div_order_sq
    {k : ℕ} (hk : 0 < k) :
    1 / (2 ^ k : ℝ) ^ 2 ≤
      4 / (mixedSpiderTunedOrder k : ℝ) ^ 2 := by sorry
