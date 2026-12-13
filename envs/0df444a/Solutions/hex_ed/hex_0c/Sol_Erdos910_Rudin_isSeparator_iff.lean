-- Prove2me | solution 1 for Erdos910.Rudin.isSeparator_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:22.223086+00:00
-- url     : https://prove2.me/submissions/928f6150-6c95-4cf5-bc09-13aecd2e9094

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]
theorem solution [T5Space E] {K F : Set E} :
    IsSeparator K F ↔ IsClosed F ∧ F ⊆ K ∧ ¬ IsPreconnected (K \ F) := by
  constructor
  · rintro ⟨hF, hFK, U, V, hU, hV, hUV, hcov, hu, hv⟩
    refine ⟨hF, hFK, fun hpc => ?_⟩
    obtain ⟨x, -, hxU, hxV⟩ := hpc U V hU hV hcov hu hv
    exact hUV.le_bot ⟨hxU, hxV⟩
  · rintro ⟨hF, hFK, hnpc⟩
    refine ⟨hF, hFK, ?_⟩
    simp only [IsPreconnected, not_forall] at hnpc
    obtain ⟨u, v, hu, hv, hsub, hNu, hNv, huv⟩ := hnpc
    rw [not_nonempty_iff_eq_empty] at huv
    set N := K \ F
    set A := N ∩ u
    set B := N ∩ v
    have hAv : Disjoint A v := by
      rw [disjoint_iff_inter_eq_empty, ← huv]; ext x; simp [A, and_assoc]
    have hBu : Disjoint B u := by
      rw [disjoint_iff_inter_eq_empty, ← huv]; ext x
      simp only [B, mem_inter_iff]; tauto
    have h1 : Disjoint (closure A) B :=
      (hAv.closure_left hv).mono_right inter_subset_right
    have h2 : Disjoint A (closure B) :=
      ((hBu.closure_left hu).mono_right inter_subset_right).symm
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      (separatedNhds_iff_disjoint.2 (completely_normal h1 h2))
    refine ⟨U, V, hU, hV, hUV, fun x hx => ?_, ?_, ?_⟩
    · rcases hsub hx with h | h
      exacts [Or.inl (hAU ⟨hx, h⟩), Or.inr (hBV ⟨hx, h⟩)]
    · obtain ⟨x, hx⟩ := hNu; exact ⟨x, hx.1, hAU hx⟩
    · obtain ⟨x, hx⟩ := hNv; exact ⟨x, hx.1, hBV hx⟩
