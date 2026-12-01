-- Prove2me | solution 1 for GreedyUniformity.greedyStep_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:45:50.881896+00:00
-- url     : https://prove2.me/submissions/0cb8d148-c9d9-49a1-bead-1b13c2004cd0

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (v : V) : I ⊆ greedyStep G I v := by
  intro x hx
  unfold greedyStep
  split
  · exact hx
  · exact Finset.mem_insert_of_mem hx
end GreedyUniformity
