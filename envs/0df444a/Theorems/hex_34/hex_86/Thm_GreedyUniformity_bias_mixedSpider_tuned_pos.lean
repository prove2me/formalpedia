-- Prove2me | Theorems.hex_34.hex_86.Thm_GreedyUniformity_bias_mixedSpider_tuned_pos
-- name    : GreedyUniformity.bias_mixedSpider_tuned_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:13:50.213341+00:00
-- url     : https://prove2.me/theorems/34863a7d-7742-51cf-aadc-87b767a84322
-- title:
--   Greedy Uniformity: bias mixed Spider tuned pos
-- statement:
--   Frozen positive-bias assertion for the tuned family.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L85-L137
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L85-L137

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.bias_mixedSpider_tuned_pos
    {k : ℕ} (hk : 0 < k) :
    0 < bias (mixedSpider k (mixedSpiderTunedL k)) := by sorry
