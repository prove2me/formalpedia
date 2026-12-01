-- Prove2me | solution 1 for GreedyUniformity.tree_uniformFibres_iff_card_eq_one_or_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:16:18.074574+00:00
-- url     : https://prove2.me/submissions/251a196b-e1bb-46b2-b888-ff78def710b6

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_5d.hex_44.Thm_GreedyUniformity_tree_uniformFibres_iff_card_le_two

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    UniformFibres G ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  rw [tree_uniformFibres_iff_card_le_two G hT]
  letI : Nonempty V := hT.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega
end GreedyUniformity
