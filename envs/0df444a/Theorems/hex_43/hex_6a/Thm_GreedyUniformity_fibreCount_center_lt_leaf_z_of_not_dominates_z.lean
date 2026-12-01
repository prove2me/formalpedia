-- Prove2me | Theorems.hex_43.hex_6a.Thm_GreedyUniformity_fibreCount_center_lt_leaf_z_of_not_dominates_z
-- name    : GreedyUniformity.fibreCount_center_lt_leaf_z_of_not_dominates_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:38.037425+00:00
-- url     : https://prove2.me/theorems/436ad71a-a04f-5dd0-a1b5-66c2ee7e7f4c
-- title:
--   Greedy Uniformity: fibre Count center lt leaf z of not dominates z
-- statement:
--   The Greedy Uniformity construction uses the fibre Count center lt leaf z of not dominates z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L496-L578
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L496-L578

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

theorem GreedyUniformity.fibreCount_center_lt_leaf_z_of_not_dominates_z
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1)
    {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A)
    (hdom : ¬ ∃ a ∈ A, G.Adj a z) :
    fibreCount G (insert y A) <
      fibreCount G (insert x (insert z A)) := by sorry
