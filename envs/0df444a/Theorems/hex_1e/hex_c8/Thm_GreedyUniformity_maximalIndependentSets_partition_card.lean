-- Prove2me | Theorems.hex_1e.hex_c8.Thm_GreedyUniformity_maximalIndependentSets_partition_card
-- name    : GreedyUniformity.maximalIndependentSets_partition_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:01.914354+00:00
-- url     : https://prove2.me/theorems/1ec8e4d4-6abd-5c1c-aa00-275818deca02
-- title:
--   Greedy Uniformity: maximal Independent Sets partition card
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Sets partition card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L69-L77
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L69-L77

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.maximalIndependentSets_partition_card
    (G : SimpleGraph V) (y : V) :
    (maximalIndependentSetsContaining G y).card +
      (maximalIndependentSetsExcluding G y).card =
        (maximalIndependentSets G).card := by sorry
