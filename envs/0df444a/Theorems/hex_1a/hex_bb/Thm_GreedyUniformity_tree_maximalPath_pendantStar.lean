-- Prove2me | Theorems.hex_1a.hex_bb.Thm_GreedyUniformity_tree_maximalPath_pendantStar
-- name    : GreedyUniformity.tree_maximalPath_pendantStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:54.564023+00:00
-- url     : https://prove2.me/theorems/1abb43be-84bb-5dde-897c-73aee8d17106
-- title:
--   Greedy Uniformity: tree maximal Path pendant Star
-- statement:
--   Structural form of the diameter-end argument used in Frozen Theorem A.
--   For a longest path of length at least two in a tree, every neighbour of the
--   second vertex except the third path vertex is a leaf.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L16-L85
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L16-L85

module
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_maximalPath_pendantStar
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length)
    (hlen : 2 ≤ p.length) :
    ∃ y z : V,
      G.Adj u y ∧ G.Adj y z ∧ u ≠ z ∧ G.degree u = 1 ∧
        ∀ w : V, G.Adj y w → w ≠ z → G.degree w = 1 := by sorry
