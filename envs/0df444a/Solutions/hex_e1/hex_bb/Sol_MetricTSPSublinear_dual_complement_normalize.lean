-- Prove2me | solution 1 for MetricTSPSublinear.dual_complement_normalize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:05:45.528333+00:00
-- url     : https://prove2.me/submissions/ed6d8eb7-8086-4790-b356-2a524db9292c

import Mathlib
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (y : Finset (Fin n) → ℝ) (hy : IsDualFeasible d S y) (x : Fin n) (hx : x ∈ S) :
    ∃ y' : Finset (Fin n) → ℝ, IsDualFeasible d S y' ∧ ∑ A, y' A = ∑ A, y A ∧
      ∀ A, x ∈ A → y' A = 0 := by
  obtain ⟨hnn, hsupp, hsep⟩ := hy
  have hout : ∀ A, ¬ A ⊆ S → y A = 0 := fun A hA => hsupp A (fun h => hA h.1)
  have hswap : ∀ g : Finset (Fin n) → ℝ,
      ∑ A, (if A ⊆ S ∧ x ∉ A then g (S \ A) else 0) = ∑ A, (if A ⊆ S ∧ x ∈ A then g A else 0) := by
    intro g
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun A => S \ A) (fun A => S \ A)
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hx, hA.2⟩⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp h).2 hA.2⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.sdiff_sdiff_eq_self hA.1
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.sdiff_sdiff_eq_self hA.1
    · intro A _; rfl
  have hsplit : ∀ g : Finset (Fin n) → ℝ, (∀ A, ¬ A ⊆ S → g A = 0) →
      ∑ A, g A = ∑ A, (if A ⊆ S ∧ x ∉ A then g A else 0) + ∑ A, (if A ⊆ S ∧ x ∈ A then g A else 0) := by
    intro g hg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    by_cases hA : A ⊆ S
    · by_cases hxA : x ∈ A <;> simp [hA, hxA]
    · simp [hA, hg A hA]
  set y' : Finset (Fin n) → ℝ := fun A => if A ⊆ S ∧ x ∉ A then y A + y (S \ A) else 0 with hy'
  have hy'split : ∀ g h : Finset (Fin n) → ℝ, ∑ A, (if A ⊆ S ∧ x ∉ A then g A + h A else 0) =
      ∑ A, (if A ⊆ S ∧ x ∉ A then g A else 0) + ∑ A, (if A ⊆ S ∧ x ∉ A then h A else 0) := by
    intro g h
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    split_ifs <;> simp
  refine ⟨y', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A; simp only [hy']; split_ifs
    · exact add_nonneg (hnn _) (hnn _)
    · exact le_rfl
  · intro A hA
    simp only [hy']
    split_ifs with h
    · have hne : A ≠ S := fun h' => h.2 (h' ▸ hx)
      have hA0 : A = ∅ := by
        by_contra h0
        exact hA ⟨h.1, Finset.nonempty_iff_ne_empty.mpr h0, hne⟩
      subst hA0
      rw [hsupp ∅ (fun h' => by simp at h'), Finset.sdiff_empty, hsupp S (fun h' => h'.2.2 rfl)]
      simp
    · rfl
  · intro u hu v hv huv
    set g : Finset (Fin n) → ℝ := fun B => if ¬ ((u ∈ B) ↔ (v ∈ B)) then y B else 0 with hg
    have hsepS : ∀ A : Finset (Fin n), (¬ ((u ∈ S \ A) ↔ (v ∈ S \ A))) ↔ ¬ ((u ∈ A) ↔ (v ∈ A)) := by
      intro A
      simp only [Finset.mem_sdiff, hu, hv, true_and]
      tauto
    have hgout : ∀ A, ¬ A ⊆ S → g A = 0 := by
      intro A hA; simp only [hg]; split_ifs <;> simp [hout A hA]
    have h1 : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))), y' A =
        ∑ A, (if A ⊆ S ∧ x ∉ A then g A + g (S \ A) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      simp only [hy']
      by_cases hc : A ⊆ S ∧ x ∉ A
      · rw [if_pos hc]
        simp only [hg]
        rw [if_congr (hsepS A) rfl rfl]
        split_ifs <;> simp
      · simp only [if_neg hc, ite_self]
    rw [h1, hy'split, hswap g, ← hsplit g hgout]
    have h2 : ∑ A, g A = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))), y A := by
      rw [Finset.sum_filter]
    rw [h2]
    exact hsep u hu v hv huv
  · simp only [hy']
    rw [hy'split, hswap y, ← hsplit y hout]
  · intro A hxA
    simp only [hy']
    rw [if_neg (fun h => h.2 hxA)]
