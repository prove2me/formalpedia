-- Prove2me | solution 1 for GreedyUniformity.fibre_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:46:40.466435+00:00
-- url     : https://prove2.me/submissions/de2c9e55-fa75-49c8-a706-72d5425b2d1a

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) (I : Finset V) (l : List V) :
    l ∈ fibre G I ↔ IsVertexOrder l ∧ greedyOutput G l = I := by
  classical
  simp [fibre, mem_vertexOrders_iff]
end GreedyUniformity
