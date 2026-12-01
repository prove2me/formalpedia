-- Prove2me | Theorems.hex_17.hex_3d.Thm_GreedyUniformity_vertexOrders_partition_firstOfThree
-- name    : GreedyUniformity.vertexOrders_partition_firstOfThree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:05.291937+00:00
-- url     : https://prove2.me/theorems/173d3514-4a91-521d-ad9c-88b7239d200a
-- title:
--   Greedy Uniformity: vertex Orders partition first Of Three
-- statement:
--   The Greedy Uniformity construction uses the vertex Orders partition first Of Three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L120-L197
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L120-L197

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.vertexOrders_partition_firstOfThree
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (vertexOrders (V := V)).card =
      (firstOfThreeOrders a b c).card +
      (firstOfThreeOrders b a c).card +
      (firstOfThreeOrders c a b).card := by sorry
