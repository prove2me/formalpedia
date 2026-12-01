-- Prove2me | Theorems.hex_30.hex_d9.Thm_GreedyUniformity_leaf_forced_into_maximal_of_center_absent
-- name    : GreedyUniformity.leaf_forced_into_maximal_of_center_absent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:45.459232+00:00
-- url     : https://prove2.me/theorems/30d90f93-1ca7-5650-b237-64564be620a3
-- title:
--   Greedy Uniformity: leaf forced into maximal of center absent
-- statement:
--   The Greedy Uniformity construction uses the leaf forced into maximal of center absent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L177-L187
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L177-L187

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.leaf_forced_into_maximal_of_center_absent
    {y z l : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    {I : Finset V} (hI : IsMaximalIndependent G I)
    (hyI : y ∉ I) (hl : l ∈ pendantLeaves G y z) :
    l ∈ I := by sorry
