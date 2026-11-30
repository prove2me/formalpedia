-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_charge_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:39.974383+00:00
-- url     : https://prove2.me/submissions/a2718e22-d4bf-4d6a-97eb-c7d4479df83b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem solution :
    (∀ {ι : Type} (s : Finset ι) (χ : ι → ℤ), (∀ i ∈ s, (4 : ℤ) ∣ χ i) → (4 : ℤ) ∣ ∑ i ∈ s, χ i) ∧
    (∀ w : ℕ, w ≤ 2 → (4 : ℤ) ∣ (w : ℤ) - 1 → w = 1) ∧
    (∀ w : ℕ, w ≤ 4 → (4 : ℤ) ∣ (w : ℤ) - 2 → w = 2) ∧
    (∀ k : ℕ, ∃ m j : ℕ, j ≤ 2 ∧ k = j + 2 * m ∧ 2 * m ≤ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι s χ h
    exact Finset.dvd_sum h
  · intro w hw ⟨c, hc⟩
    omega
  · intro w hw ⟨c, hc⟩
    omega
  · intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k ≤ 2
      · exact ⟨0, k, hk, by ring, by omega⟩
      · obtain ⟨m, j, hj, hkj, _⟩ := ih (k - 2) (by omega)
        exact ⟨m + 1, j, hj, by omega, by omega⟩
