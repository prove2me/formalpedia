-- Prove2me | Theorems.hex_06.hex_a1.Thm_GreedyUniformity_mixedSpiderCenterSet_independent
-- name    : GreedyUniformity.mixedSpiderCenterSet_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:31.905784+00:00
-- url     : https://prove2.me/theorems/06a11489-0361-5854-a6ef-044e44aadf00
-- title:
--   Greedy Uniformity: mixed Spider Center Set independent
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Center Set independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L85-L89
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L85-L89

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderCenterSet_independent :
    IsIndependent (mixedSpider k l) (mixedSpiderCenterSet k l) := by sorry
