-- Prove2me | Theorems.hex_17.hex_04.Thm_GreedyUniformity_sum_fibreCount_eq_vertexOrders_card
-- name    : GreedyUniformity.sum_fibreCount_eq_vertexOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:39.786803+00:00
-- url     : https://prove2.me/theorems/1704a2e9-ca76-5f59-8c4c-e81fa54dc044
-- title:
--   Greedy Uniformity: sum fibre Count eq vertex Orders card
-- statement:
--   The Greedy Uniformity construction uses the sum fibre Count eq vertex Orders card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L285-L300
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L285-L300

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.sum_fibreCount_eq_vertexOrders_card (G : SimpleGraph V) :
    (∑ I ∈ maximalIndependentSets G, fibreCount G I) =
      (vertexOrders (V := V)).card := by sorry
