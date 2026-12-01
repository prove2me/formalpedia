-- Prove2me | Theorems.hex_28.hex_ba.Thm_GreedyUniformity_not_precedes_reverse_of_isVertexOrder
-- name    : GreedyUniformity.not_precedes_reverse_of_isVertexOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:11.309202+00:00
-- url     : https://prove2.me/theorems/28bacba5-84fa-5fc8-ac01-70fcd93bb7fe
-- title:
--   Greedy Uniformity: not precedes reverse of is Vertex Order
-- statement:
--   The Greedy Uniformity construction uses the not precedes reverse of is Vertex Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L51-L60
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L51-L60

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.not_precedes_reverse_of_isVertexOrder
    {order : List V} (horder : IsVertexOrder order)
    {x y : V} (hxy : x ≠ y)
    (hxyPrec : Precedes order x y) :
    ¬ Precedes order y x := by sorry
