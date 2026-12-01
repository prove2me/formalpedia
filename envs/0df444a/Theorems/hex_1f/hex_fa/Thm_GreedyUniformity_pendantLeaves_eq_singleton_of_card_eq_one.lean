-- Prove2me | Theorems.hex_1f.hex_fa.Thm_GreedyUniformity_pendantLeaves_eq_singleton_of_card_eq_one
-- name    : GreedyUniformity.pendantLeaves_eq_singleton_of_card_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:58:27.86179+00:00
-- url     : https://prove2.me/theorems/1ffaf728-356d-5b28-9ced-6b9e437eca4b
-- title:
--   Greedy Uniformity: pendant Leaves eq singleton of card eq one
-- statement:
--   The Greedy Uniformity construction uses the pendant Leaves eq singleton of card eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L24-L31
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L24-L31

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.pendantLeaves_eq_singleton_of_card_eq_one
    {y z x : V} (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1) :
    pendantLeaves G y z = {x} := by sorry
