-- Prove2me | solution 2 for IOM.caseB_count_eq_and_le
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T20:59:14.247294+00:00
-- url     : https://prove2.me/submissions/11a90418-e20d-4536-8a56-dd7541904ba0

import Mathlib.Algebra.BigOperators.Fin

namespace IOM.CB

theorem sum_lt (q : ℕ) (m : Fin q → ℕ) :
    ∑ i : Fin q, (∑ i' : Fin q with i' < i, (m i' + 1) + (i : ℕ) * (m i + 1)) =
      (q - 1) * ∑ i : Fin q, (m i + 1) := by
  have h1 : ∑ i : Fin q, ∑ i' : Fin q with i' < i, (m i' + 1) =
      ∑ i' : Fin q, (q - 1 - (i' : ℕ)) * (m i' + 1) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i' => Finset.univ.filter (fun i : Fin q => i' < i))]
    · apply Finset.sum_congr rfl
      intro i' _
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      have : Finset.univ.filter (fun i : Fin q => i' < i) = Finset.Ioi i' := by ext; simp
      rw [this, Fin.card_Ioi]
    · intro x y; simp [and_comm]
  rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := i.2
  rw [← add_mul]; congr 1; omega

end IOM.CB

theorem solution (q : ℕ) (m : Fin q → ℕ) :
    ∑ i : Fin q, (∑ i' : Fin q with i' < i, (m i' + 1) + (i : ℕ) * (m i + 1)) =
      (q - 1) * ∑ i : Fin q, (m i + 1) ∧
    ∀ σ, ∑ i : Fin q, m i ≤ σ → (q - 1) * ∑ i : Fin q, (m i + 1) ≤ (q - 1) * (σ + q) := by
  refine ⟨IOM.CB.sum_lt q m, fun σ hσ => Nat.mul_le_mul_left _ ?_⟩
  rw [Finset.sum_add_distrib]
  simp
  omega
