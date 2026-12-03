-- Prove2me | solution 1 for CSPIdealMem.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T03:07:05.760366+00:00
-- url     : https://prove2.me/submissions/b17a96d0-84c2-4d88-8a8f-1f986b8858b5

import Mathlib
import Definitions.hex_ed.hex_4e.Def_CSPIdealMem_Polymorphism

open CSPIdealMem
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (Γ : ConstraintLanguage α) (F : (α → α) → ℚ)
    (e : α → α) (he : IsEndomorphism Γ e) (hFe : F e ≠ 0)
    (hmin : ∀ e' : α → α, IsEndomorphism Γ e' → F e' ≠ 0 →
      (leftIdeal Γ e).ncard ≤ (leftIdeal Γ e').ncard)
    (h : α → α) (hh : IsEndomorphism Γ h) (hFh : F (h ∘ e) ≠ 0) :
    ∃ k : α → α, IsEndomorphism Γ k ∧ k ∘ h ∘ e = e ∧ ∀ b ∈ Set.range e, k (h b) = b := by
  have hid : IsEndomorphism Γ id := by
    intro i r hr
    simpa using hr
  have hcomp : ∀ u v, IsEndomorphism Γ u → IsEndomorphism Γ v → IsEndomorphism Γ (u ∘ v) := by
    intro u v hu hv i r hr
    exact hu i (v ∘ r) (hv i r hr)
  have hsub : leftIdeal Γ (h ∘ e) ⊆ leftIdeal Γ e := by
    rintro f ⟨u,hu,rfl⟩
    exact ⟨u ∘ h,hcomp u h hu hh,rfl⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub (hmin _ (hcomp h e hh he) hFh)
  have hmem : e ∈ leftIdeal Γ e := ⟨id,hid,rfl⟩
  rw [← heq] at hmem
  obtain ⟨k,hk,hke⟩ := hmem
  refine ⟨k,hk,hke.symm,?_⟩
  rintro b ⟨x,rfl⟩
  exact (congrFun hke x).symm
