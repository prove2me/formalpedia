-- Prove2me | solution 1 for Besicovitch.exists_isClopen_between_connectedComponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:26.50358+00:00
-- url     : https://prove2.me/submissions/d7ea07d7-4b45-4cfb-b0ac-6c8613730fe1

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {x : X} {U : Set X} (hU : IsOpen U)
    (hcomponent : connectedComponent x ⊆ U) :
    ∃ H : Set X, IsClopen H ∧ connectedComponent x ⊆ H ∧ H ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hcomponent
  have hfinite := hU.isClosed_compl.isCompact.inter_iInter_nonempty
    (fun s : {s : Set X // IsClopen s ∧ x ∈ s} ↦ s) fun s ↦ s.2.1.1
  rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at hfinite
  obtain ⟨sets, hsets⟩ :=
    hfinite (disjoint_compl_left_iff_subset.2 hcomponent)
  refine ⟨⋂ s ∈ sets, Subtype.val s, ?_, ?_, ?_⟩
  · exact isClopen_biInter_finset fun s _ ↦ s.2.1
  · rw [connectedComponent_eq_iInter_isClopen]
    intro y hy
    exact mem_iInter₂.2 fun s _ ↦ mem_iInter.1 hy s
  · rwa [← disjoint_compl_left_iff_subset, disjoint_iff_inter_eq_empty,
      ← not_nonempty_iff_eq_empty]
end Besicovitch
