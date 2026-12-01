-- Prove2me | Theorems.hex_24.hex_14.Thm_GreedyUniformity_binomialAverageQ_W_eq_zero
-- name    : GreedyUniformity.binomialAverageQ_W_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:31.004569+00:00
-- url     : https://prove2.me/theorems/2414bbd3-6a36-5249-9dd5-c1d144739d50
-- title:
--   Greedy Uniformity: binomial Average Q W eq zero
-- statement:
--   The binomial average of W is zero.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L51-L93
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L51-L93

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_W_eq_zero
    {k : ℕ} (hk : 0 < k) :
    binomialAverageQ k (mixedSpiderW k) = 0 := by sorry
