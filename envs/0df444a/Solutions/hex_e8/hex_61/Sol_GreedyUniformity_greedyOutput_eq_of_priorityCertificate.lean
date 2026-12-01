-- Prove2me | solution 1 for GreedyUniformity.greedyOutput_eq_of_priorityCertificate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:09.473721+00:00
-- url     : https://prove2.me/submissions/24201c51-f7e7-4506-b22a-eb87c988952d

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_ec.hex_1a.Thm_GreedyUniformity_greedyScan_take_eq_inter
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {I : Finset V} {l : List V}
    (hcert : PriorityCertificate G I l) :
    greedyOutput G l = I := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  rcases hcert with ⟨hl, hI, hprio⟩
  have hnodup : l.Nodup := isVertexOrder_nodup hl
  have hsub : I ⊆ l.toFinset := by
    intro x hx
    exact by
      simp only [List.mem_toFinset]
      exact isVertexOrder_complete hl x
  have hscan :=
    greedyScan_take_eq_inter G l I hnodup hI.2.1 hprio l.length
  have hscan' : greedyList G l = I := by
    unfold greedyList
    simpa [Finset.inter_eq_left.mpr hsub] using hscan
  simpa [greedyOutput] using hscan'
end GreedyUniformity
