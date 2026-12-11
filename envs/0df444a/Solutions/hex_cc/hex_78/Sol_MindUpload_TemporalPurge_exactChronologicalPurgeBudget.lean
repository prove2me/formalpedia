-- Prove2me | solution 1 for MindUpload.TemporalPurge.exactChronologicalPurgeBudget
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:38:28.512452+00:00
-- url     : https://prove2.me/submissions/9d1ee072-6969-4609-937a-595f1b6d81f6

import Mathlib

set_option autoImplicit false

theorem solution
    (A B K s t g H : ℕ) (hst : t ≤ s) :
    (∃ i j : ℕ, i ≤ A ∧ j ≤ B ∧ i+j ≤ K ∧ H ≤ g+s*i+t*j) ↔
      H ≤ g+s*(min A K)+t*(min B (K-min A K)) := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, hH⟩
    refine le_trans hH ?_
    have h1 : g + s*i + t*j ≤ g + s*(min A K) + t*(min B (K - min A K)) := by
      by_cases hAK : A ≤ K
      · have hm : min A K = A := min_eq_left hAK
        rw [hm]
        by_cases hjm : j ≤ min B (K - A)
        · have := Nat.mul_le_mul_left s hi
          have := Nat.mul_le_mul_left t hjm
          omega
        · have hjK : K - A < j := by
            have := min_le_right B (K - A); omega
          obtain ⟨e, he⟩ : ∃ e, j = (K - A) + e := ⟨j - (K - A), by omega⟩
          obtain ⟨c, hc⟩ : ∃ c, A = i + c := ⟨A - i, by omega⟩
          have hec : e ≤ c := by omega
          have hmin : min B (K - A) = K - A := min_eq_right (by omega)
          rw [hmin]
          have h1 : t * e ≤ s * c := Nat.mul_le_mul hst hec
          have h2 : t * j = t * (K - A) + t * e := by rw [he, Nat.mul_add]
          have h3 : s * A = s * i + s * c := by rw [hc, Nat.mul_add]
          omega
      · have hm : min A K = K := min_eq_right (by omega)
        rw [hm]
        have hK : K - K = 0 := Nat.sub_self K
        rw [hK]
        simp only [min_zero, mul_zero, add_zero]
        -- j + i ≤ K, t ≤ s
        have h2 : t * j ≤ s * j := Nat.mul_le_mul_right j hst
        have h3 : s * (i + j) ≤ s * K := Nat.mul_le_mul_left s hij
        rw [Nat.mul_add] at h3
        omega
    exact h1
  · intro h
    refine ⟨min A K, min B (K - min A K), min_le_left _ _, min_le_left _ _, ?_, h⟩
    have := min_le_right B (K - min A K)
    have := min_le_right A K
    omega
