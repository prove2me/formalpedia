-- Prove2me | Theorems.hex_26.hex_2c.Thm_GreedyUniformity_sum_choose_mul_mixedSpiderWReal_sq
-- name    : GreedyUniformity.sum_choose_mul_mixedSpiderWReal_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:13:23.624527+00:00
-- url     : https://prove2.me/theorems/262cb14c-4da5-5159-b230-d2ce654dbadb
-- title:
--   Greedy Uniformity: sum choose mul mixed Spider WReal sq
-- statement:
--   The Greedy Uniformity construction uses the sum choose mul mixed Spider WReal sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L101-L108
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L101-L108

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.sum_choose_mul_mixedSpiderWReal_sq (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * mixedSpiderWReal k j ^ 2) =
      (k : ℝ) * (2 ^ k : ℝ) := by sorry
