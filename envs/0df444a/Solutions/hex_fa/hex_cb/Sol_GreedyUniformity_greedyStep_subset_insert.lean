-- Prove2me | solution 1 for GreedyUniformity.greedyStep_subset_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:50.928021+00:00
-- url     : https://prove2.me/submissions/c8840bd7-a7ca-49bf-9a51-4e9b48690697

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (v : V) :
    greedyStep G I v ⊆ insert v I := by
  intro x hx
  unfold greedyStep at hx
  split at hx
  · exact Finset.mem_insert_of_mem hx
  · exact hx
end GreedyUniformity
