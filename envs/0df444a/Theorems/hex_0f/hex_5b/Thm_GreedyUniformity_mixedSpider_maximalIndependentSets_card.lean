-- Prove2me | Theorems.hex_0f.hex_5b.Thm_GreedyUniformity_mixedSpider_maximalIndependentSets_card
-- name    : GreedyUniformity.mixedSpider_maximalIndependentSets_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:30.952795+00:00
-- url     : https://prove2.me/theorems/0f5b1543-ff4e-5e79-b946-f6702ca31853
-- title:
--   Greedy Uniformity: mixed Spider maximal Independent Sets card
-- statement:
--   Frozen B1: T_{k,l} has exactly 2^k+1 maximal independent sets.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L219-L234
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L219-L234

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpider_maximalIndependentSets_card
    (hl : 0 < l) :
    (maximalIndependentSets (mixedSpider k l)).card = 2 ^ k + 1 := by sorry
