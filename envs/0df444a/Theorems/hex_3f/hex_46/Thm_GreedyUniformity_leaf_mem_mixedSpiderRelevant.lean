-- Prove2me | Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
-- name    : GreedyUniformity.leaf_mem_mixedSpiderRelevant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:10:36.350163+00:00
-- url     : https://prove2.me/theorems/3f46e6bd-e60e-5a28-a5a4-8b0aeb735ffa
-- title:
--   Greedy Uniformity: leaf mem mixed Spider Relevant
-- statement:
--   The Greedy Uniformity construction uses the leaf mem mixed Spider Relevant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L110-L122
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L110-L122

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.leaf_mem_mixedSpiderRelevant
    (S : Finset (Fin k)) (r : Fin l) :
    leaf r ∈ mixedSpiderRelevant (l := l) S := by sorry
