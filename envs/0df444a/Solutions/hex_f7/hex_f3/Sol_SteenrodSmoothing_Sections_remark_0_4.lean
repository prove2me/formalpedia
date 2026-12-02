-- Prove2me | solution 1 for SteenrodSmoothing.Sections.remark_0_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:36:15.471192+00:00
-- url     : https://prove2.me/submissions/5043d68b-c20f-461e-bbce-21bd246b9d8f

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped ContDiff Manifold Topology
namespace SteenrodSmoothing.Sections

theorem _root_.solution
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [T2Space M] [ParacompactSpace M] [ConnectedSpace M] :
    SigmaCompactSpace M  := by
  classical
  haveI : LocallyCompactSpace EM := inferInstance
  haveI : LocallyCompactSpace HM := I.locallyCompactSpace
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  have hcl : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) := by
    intro x
    exact exists_isOpen_mem_isCompact_closure x
  choose V hVo hxV hVc using hcl
  obtain ⟨β, t, hto, htc, htl, htV⟩ := ParacompactSpace.locallyFinite_refinement M V hVo
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  have htcomp : ∀ b, IsCompact (closure (t b)) := by
    intro b
    obtain ⟨a, ha⟩ := htV b
    exact (hVc a).of_isClosed_subset isClosed_closure (closure_mono ha)
  obtain ⟨x0⟩ := (inferInstance : Nonempty M)
  let N : Set M → Set M := fun K => K ∪ ⋃ b ∈ {b | (t b ∩ K).Nonempty}, closure (t b)
  have hNc : ∀ K, IsCompact K → IsCompact (N K) := by
    intro K hK
    have hfin : {b | (t b ∩ K).Nonempty}.Finite := htl.finite_nonempty_inter_compact hK
    exact hK.union (hfin.isCompact_biUnion fun b _ => htcomp b)
  let Ks : ℕ → Set M := fun n => N^[n] {x0}
  have hKsucc : ∀ n, Ks (n + 1) = N (Ks n) := fun n => Function.iterate_succ_apply' N n {x0}
  have hKc : ∀ n, IsCompact (Ks n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih =>
      rw [hKsucc]
      exact hNc _ ih
  have hKmono : ∀ n, Ks n ⊆ Ks (n + 1) := fun n => by
    rw [hKsucc]; exact Set.subset_union_left
  have hmeet : ∀ n b, (t b ∩ Ks n).Nonempty → closure (t b) ⊆ Ks (n + 1) := by
    intro n b hb
    rw [hKsucc]
    intro y hy
    exact Or.inr (Set.mem_biUnion hb hy)
  set W : Set M := ⋃ n, Ks n with hW
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (show x ∈ ⋃ b, t b by rw [htc]; trivial)
    refine ⟨t b, ?_, hto b, hb⟩
    intro y hy
    exact Set.mem_iUnion.2 ⟨n + 1, hmeet n b ⟨x, hb, hn⟩ (subset_closure hy)⟩
  have hWclosed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (show x ∈ ⋃ b, t b by rw [htc]; trivial)
    obtain ⟨y, hyb, hyW⟩ := mem_closure_iff.1 hx (t b) (hto b) hb
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hyW
    exact Set.mem_iUnion.2 ⟨n + 1, hmeet n b ⟨y, hyb, hn⟩ (subset_closure hb)⟩
  have hWne : W.Nonempty := ⟨x0, Set.mem_iUnion.2 ⟨0, rfl⟩⟩
  have hWuniv : W = Set.univ := IsClopen.eq_univ ⟨hWclosed, hWopen⟩ hWne
  exact SigmaCompactSpace_iff_exists_compact_covering.2 ⟨Ks, hKc, hWuniv⟩


end SteenrodSmoothing.Sections

