-- Prove2me | Theorems.hex_21.hex_c9.Thm_GreedyUniformity_mixedSpiderRelevant_card
-- name    : GreedyUniformity.mixedSpiderRelevant_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:10:58.814295+00:00
-- url     : https://prove2.me/theorems/21c929ef-c0bd-50e9-a535-dedfcb8a5b26
-- title:
--   Greedy Uniformity: mixed Spider Relevant card
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Relevant card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L129-L184
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L129-L184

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

theorem GreedyUniformity.mixedSpiderRelevant_card
    (S : Finset (Fin k)) :
    (mixedSpiderRelevant (l := l) S).card =
      l + 2 * S.card + 1 := by sorry
