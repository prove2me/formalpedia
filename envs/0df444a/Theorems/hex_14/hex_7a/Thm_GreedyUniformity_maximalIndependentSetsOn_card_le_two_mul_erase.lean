-- Prove2me | Theorems.hex_14.hex_7a.Thm_GreedyUniformity_maximalIndependentSetsOn_card_le_two_mul_erase
-- name    : GreedyUniformity.maximalIndependentSetsOn_card_le_two_mul_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:28.284458+00:00
-- url     : https://prove2.me/theorems/147aabd8-ddfd-5b2c-bb34-cbd7ac915373
-- title:
--   Greedy Uniformity: maximal Independent Sets On card le two mul erase
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Sets On card le two mul erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L138-L228
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L138-L228

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.maximalIndependentSetsOn_card_le_two_mul_erase
    (G : SimpleGraph V) (S : Finset V) (z : V) :
    (maximalIndependentSetsOn G S).card ≤
      2 * (maximalIndependentSetsOn G (S.erase z)).card := by sorry
