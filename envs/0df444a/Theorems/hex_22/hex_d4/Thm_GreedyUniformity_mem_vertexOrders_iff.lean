-- Prove2me | Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff
-- name    : GreedyUniformity.mem_vertexOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:39.503629+00:00
-- url     : https://prove2.me/theorems/22d4b781-4fcc-5854-babb-dcbc3d8dfb51
-- title:
--   Greedy Uniformity: mem vertex Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem vertex Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L105-L109
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L105-L109

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.mem_vertexOrders_iff {l : List V} :
    l ∈ vertexOrders (V := V) ↔ IsVertexOrder l := by sorry
