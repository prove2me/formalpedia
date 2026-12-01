-- Prove2me | solution 1 for GreedyUniformity.greedyScan_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:46:29.096222+00:00
-- url     : https://prove2.me/submissions/9ae0b567-43f1-42e4-8e9f-10215987a26f

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_f4.hex_d2.Thm_GreedyUniformity_greedyStep_subset

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (l : List V) : I ⊆ greedyScan G I l := by
  induction l generalizing I with
  | nil =>
      intro x hx
      exact hx
  | cons v l ih =>
      intro x hx
      exact ih (greedyStep G I v) (greedyStep_subset G I v hx)
end GreedyUniformity
