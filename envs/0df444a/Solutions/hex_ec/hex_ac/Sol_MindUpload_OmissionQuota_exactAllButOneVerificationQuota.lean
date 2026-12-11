-- Prove2me | solution 1 for MindUpload.OmissionQuota.exactAllButOneVerificationQuota
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:32:06.200877+00:00
-- url     : https://prove2.me/submissions/a2bcfaa7-413b-43f7-9f9d-35e314ec4219

import Mathlib
open scoped BigOperators
lemma mu_aux {I : Type*} [DecidableEq I] (a b : I → ℕ) (hab : ∀ i, a i ≤ b i) (s : Finset I) :
    ∀ m : ℕ, ∑ i ∈ s, a i ≤ m → m ≤ ∑ i ∈ s, b i →
      ∃ o : I → ℕ, (∀ i ∈ s, a i ≤ o i ∧ o i ≤ b i) ∧ ∑ i ∈ s, o i = m := by
  induction s using Finset.induction_on with
  | empty => intro m h1 h2; exact ⟨fun _ => 0, by simp, by simp at h1 h2 ⊢; omega⟩
  | insert j s hj ih =>
    intro m h1 h2
    rw [Finset.sum_insert hj] at h1 h2
    have hj' := hab j
    have hAB : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i := Finset.sum_le_sum fun i _ => hab i
    generalize hA : ∑ i ∈ s, a i = A at *
    generalize hB : ∑ i ∈ s, b i = B at *
    generalize hc : max (a j) (m - B) = c
    have hc1 : a j ≤ c := hc ▸ le_max_left _ _
    have hc2 : m - B ≤ c := hc ▸ le_max_right _ _
    have hc3 : c = a j ∨ c = m - B := by
      rcases max_choice (a j) (m - B) with h | h <;> rw [h] at hc <;> omega
    obtain ⟨o, ho, hs⟩ := ih (m - c) (by omega) (by omega)
    refine ⟨fun i => if i = j then c else o i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp; omega
      · have : i ≠ j := fun h => hj (h ▸ hi)
        simp [this]; exact ho i hi
    · rw [Finset.sum_insert hj]
      simp only [if_true]
      rw [Finset.sum_congr rfl (fun i hi => by rw [if_neg (show i ≠ j from fun h => hj (h ▸ hi))] : ∀ i ∈ s, (if i = j then c else o i) = o i)]
      have e : c + (m - c) = m := by omega
      rw [← hs] at e
      exact e

theorem solution
    {I : Type*} [Fintype I] [DecidableEq I] (M : ℕ) (l u : I → ℕ) :
    (∃ omissions : I → ℕ, (∑ i, omissions i) = M ∧
      ∀ i, omissions i ≤ M ∧ l i ≤ M-omissions i ∧ M-omissions i ≤ u i) ↔
    (∀ i, l i ≤ min M (u i)) ∧
      (∑ i, (M-u i)) ≤ M ∧ M ≤ ∑ i, (M-l i) := by
  constructor
  · rintro ⟨o, hs, ho⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := ho i; omega
    · rw [← hs]; exact Finset.sum_le_sum fun i _ => by have := ho i; omega
    · rw [← hs]; exact Finset.sum_le_sum fun i _ => by have := ho i; omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨o, ho, hs⟩ := mu_aux (fun i => M - u i) (fun i => M - l i)
      (fun i => by have := h1 i; simp only [le_min_iff] at this; omega) Finset.univ M h2 h3
    refine ⟨o, hs, fun i => ?_⟩
    have := ho i (Finset.mem_univ _)
    have h := h1 i; simp only [le_min_iff] at h
    omega
