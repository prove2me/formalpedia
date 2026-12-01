-- Prove2me | Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
-- name    : GreedyUniformity.greedyOutput_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:40.573272+00:00
-- url     : https://prove2.me/theorems/2c2fd86b-25f1-5c00-8671-7f4205dff273
-- title:
--   Greedy Uniformity: greedy Output maximal
-- statement:
--   The Greedy Uniformity construction uses the greedy Output maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L98-L103
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L98-L103

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.greedyOutput_maximal (G : SimpleGraph V) {l : List V}
    (hl : IsVertexOrder l) :
    IsMaximalIndependent G (greedyOutput G l) := by sorry
