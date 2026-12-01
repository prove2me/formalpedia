-- Prove2me | Theorems.hex_43.hex_4d.Thm_GreedyUniformity_tree_isK1OrK2_iff_card_eq_one_or_two
-- name    : GreedyUniformity.tree_isK1OrK2_iff_card_eq_one_or_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:01:25.544406+00:00
-- url     : https://prove2.me/theorems/434d4e7f-4055-5d99-86ab-bc7da663ca7d
-- title:
--   Greedy Uniformity: tree is K1 Or K2 iff card eq one or two
-- statement:
--   The Greedy Uniformity construction uses the tree is K1 Or K2 iff card eq one or two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L111-L136
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L111-L136

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_isK1OrK2_iff_card_eq_one_or_two
    (G : SimpleGraph V) (hT : G.IsTree) :
    IsK1OrK2 G ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by sorry
