-- Prove2me | solution 1 for MlDsaRing.negMul_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:01:15.421189+00:00
-- url     : https://prove2.me/submissions/6a188709-e600-44ef-afe9-5c13ba21f10c

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

theorem solution {n : ℕ} [NeZero n] (τ η : ℕ) (c s : Fin n → ℤ)
    (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (hw : MlDsaRing.weight c ≤ τ)
    (hs : ∀ j, |s j| ≤ (η : ℤ)) (k : Fin n) :
    |MlDsaRing.negMul c s k| ≤ ((τ * η : ℕ) : ℤ) := by
  unfold MlDsaRing.negMul
  have key : ∀ i : Fin n, |(if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)| ≤
      if c i ≠ 0 then (η : ℤ) else 0 := by
    intro i
    have hsgn : |(if i ≤ k then (1 : ℤ) else -1)| = 1 := by split_ifs <;> simp
    rw [abs_mul, abs_mul, hsgn, one_mul]
    by_cases h : c i = 0
    · simp [h]
    · have h1 : |c i| = 1 := by
        rcases hc i with h0 | h1 | h2
        · exact absurd h0 h
        · simp [h1]
        · simp [h2]
      rw [if_pos h, h1, one_mul]
      exact hs _
  calc |∑ i : Fin n, (if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)|
      ≤ ∑ i : Fin n, |(if i ≤ k then (1 : ℤ) else -1) * c i * s (k - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (if c i ≠ 0 then (η : ℤ) else 0) := Finset.sum_le_sum (fun i _ => key i)
    _ = (MlDsaRing.weight c : ℤ) * η := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ((τ * η : ℕ) : ℤ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
