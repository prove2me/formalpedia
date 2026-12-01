-- Prove2me | solution 1 for GreedyUniformity.greedyOutput_priorityCertificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:46.496912+00:00
-- url     : https://prove2.me/submissions/aa28ab46-fa45-4c23-b221-97608a7d363a

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_13.hex_9f.Thm_GreedyUniformity_greedyList_rejected_has_predecessor
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {l : List V}
    (hl : IsVertexOrder l) :
    PriorityCertificate G (greedyOutput G l) l := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  refine ⟨hl, greedyOutput_maximal G hl, ?_⟩
  intro w hw
  have hwl : w ∈ l := isVertexOrder_complete hl w
  rcases List.append_of_mem hwl with ⟨a, b, rfl⟩
  have hw' : w ∉ greedyList G (a ++ w :: b) := by
    simpa [greedyOutput] using hw
  rcases greedyList_rejected_has_predecessor G a b w hw' with
    ⟨u, hu, hadj, hprec⟩
  exact ⟨u, by simpa [greedyOutput] using hu, hadj, hprec⟩
end GreedyUniformity
