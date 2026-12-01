-- Prove2me | Theorems.hex_13.hex_9f.Thm_GreedyUniformity_greedyList_rejected_has_predecessor
-- name    : GreedyUniformity.greedyList_rejected_has_predecessor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:22.715608+00:00
-- url     : https://prove2.me/theorems/139fb341-d11c-5517-a435-836b4393935e
-- title:
--   Greedy Uniformity: greedy List rejected has predecessor
-- statement:
--   The Greedy Uniformity construction uses the greedy List rejected has predecessor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L102-L130
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L102-L130

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.greedyList_rejected_has_predecessor (a b : List V) (w : V)
    (hw : w ∉ greedyList G (a ++ w :: b)) :
    ∃ u ∈ greedyList G (a ++ w :: b),
      G.Adj u w ∧ Precedes (a ++ w :: b) u w := by sorry
