-- Prove2me | Theorems.hex_23.hex_e4.Thm_GreedyUniformity_swap_leaf_fibre_to_center
-- name    : GreedyUniformity.swap_leaf_fibre_to_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:24.659849+00:00
-- url     : https://prove2.me/theorems/23e4c1d3-9362-5e46-be9c-59b26c31cb67
-- title:
--   Greedy Uniformity: swap leaf fibre to center
-- statement:
--   The Greedy Uniformity construction uses the swap leaf fibre to center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L258-L329
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L258-L329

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

theorem GreedyUniformity.swap_leaf_fibre_to_center
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A)
    {l : List V} (hl : l ∈ fibre G (insert x A)) :
    l.map (Equiv.swap x y) ∈ fibre G (insert y A) := by sorry
