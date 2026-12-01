-- Prove2me | Theorems.hex_19.hex_58.Thm_GreedyUniformity_tree_greedyLawEqUniform_iff_card_eq_one_or_two
-- name    : GreedyUniformity.tree_greedyLawEqUniform_iff_card_eq_one_or_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:01:25.512459+00:00
-- url     : https://prove2.me/theorems/1958afb8-c137-5d06-ba86-9f93b638759b
-- title:
--   Greedy Uniformity: tree greedy Law Eq Uniform iff card eq one or two
-- statement:
--   Frozen Theorem A, exact finite-law form.  For a finite tree, the greedy
--   terminal law is uniform exactly in the one-vertex and two-vertex cases
--   ((K_1) and (K_2)).
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L142-L147
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L142-L147

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_greedyLawEqUniform_iff_card_eq_one_or_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    GreedyLawEqUniform G ↔
      Fintype.card V = 1 ∨ Fintype.card V = 2 := by sorry
