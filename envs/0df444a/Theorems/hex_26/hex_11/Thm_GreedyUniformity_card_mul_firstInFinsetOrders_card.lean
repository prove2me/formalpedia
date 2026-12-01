-- Prove2me | Theorems.hex_26.hex_11.Thm_GreedyUniformity_card_mul_firstInFinsetOrders_card
-- name    : GreedyUniformity.card_mul_firstInFinsetOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:57:53.343195+00:00
-- url     : https://prove2.me/theorems/2611913c-2959-5f47-8b39-823008d58c20
-- title:
--   Greedy Uniformity: card mul first In Finset Orders card
-- statement:
--   Exact first-element count in a nonempty finite relevant set.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L194-L218
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L194-L218

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.card_mul_firstInFinsetOrders_card
    (R : Finset V) (hR : R.Nonempty) (a : V) (ha : a ∈ R) :
    R.card * (firstInFinsetOrders R hR a).card =
      (vertexOrders (V := V)).card := by sorry
