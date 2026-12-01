-- Prove2me | Theorems.hex_36.hex_eb.Thm_GreedyUniformity_greedyList_independent
-- name    : GreedyUniformity.greedyList_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:38.546795+00:00
-- url     : https://prove2.me/theorems/36eb8f9a-c4dd-5440-8cc0-b570a0ca6e7a
-- title:
--   Greedy Uniformity: greedy List independent
-- statement:
--   The Greedy Uniformity construction uses the greedy List independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L75-L79
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L75-L79

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyList_independent (l : List V) :
    IsIndependent G (greedyList G l) := by sorry
