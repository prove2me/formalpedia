-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_cycle_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:57.571217+00:00
-- url     : https://prove2.me/submissions/429b6c05-d651-4dd3-851e-1696ffb63bf5

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

theorem solution :
    (∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.sum = l.length + 1 →
      (l.filter (fun x => x = 2)).length = 1 ∧ ∀ x ∈ l, x = 1 ∨ x = 2) ∧
    (∀ (N : ℕ) (r : ℂ), Odd N → (-r) ^ N = 1 → 1 - r ≠ 0) := by
  refine ⟨?_, ?_⟩
  · have base : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons y t ih =>
        intro h; simp only [List.length_cons, List.sum_cons]
        have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have := h y List.mem_cons_self; omega
    have ones : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.sum = l.length → ∀ x ∈ l, x = 1 := by
      intro l; induction l with
      | nil => simp
      | cons y t ih =>
        intro h hs x hx
        simp only [List.length_cons, List.sum_cons] at hs
        have ht := base t (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have hy := h y List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) x hx
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons y t ih =>
      intro h hs
      simp only [List.length_cons, List.sum_cons] at hs
      have h' : ∀ x ∈ t, 1 ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have ht := base t h'
      have hy := h y List.mem_cons_self
      have : y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl
      · obtain ⟨h1, h2⟩ := ih h' (by omega)
        refine ⟨by simpa using h1, ?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact h2 x hx
      · have h1 := ones t h' (by omega)
        have hf : t.filter (fun x => x = 2) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp [h1 x hx]
        refine ⟨by simp [hf], ?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl (h1 x hx)
  · intro N r hN hr h0
    have : r = 1 := (sub_eq_zero.mp h0).symm
    rw [this, hN.neg_one_pow] at hr
    have h2 : (2 : ℂ) = 0 := by linear_combination -hr
    norm_num at h2
