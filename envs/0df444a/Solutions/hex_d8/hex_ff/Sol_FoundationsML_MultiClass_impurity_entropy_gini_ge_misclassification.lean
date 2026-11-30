-- Prove2me | solution 1 for FoundationsML.MultiClass.impurity_entropy_gini_ge_misclassification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:31.159993+00:00
-- url     : https://prove2.me/submissions/a4094f1d-54ac-4ffa-ac48-7e172eeb3ccc

import Mathlib

theorem solution {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∑ l, p l = 1) :
    1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p ≤ ∑ l, p l * (1 - p l) ∧
    1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p ≤
      -∑ l, p l * Real.logb 2 (p l) := by
  set q := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p with hq
  have hle : ∀ l, p l ≤ q := fun l => Finset.le_sup' p (Finset.mem_univ l)
  have hq0 : 0 < q := by
    by_contra h
    push_neg at h
    have : ∑ l, p l ≤ ∑ _l : Fin k, (0 : ℝ) := Finset.sum_le_sum fun l _ => (hle l).trans h
    simp at this; linarith
  constructor
  · have : ∑ l, p l * (1 - p l) = 1 - ∑ l, p l * p l := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]
    rw [this]
    have : ∑ l, p l * p l ≤ ∑ l, p l * q :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (hp0 l)
    rw [← Finset.sum_mul, hp1, one_mul] at this
    linarith
  · have h1 : ∑ l, p l * Real.logb 2 (p l) ≤ ∑ l, p l * Real.logb 2 q := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases (hp0 l).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) h (hle l)) (hp0 l)
    rw [← Finset.sum_mul, hp1, one_mul] at h1
    have hq1 : q ≤ 1 := by
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) p
      rw [← hq] at hl
      rw [hl]
      calc p l = ∑ j ∈ {l}, p j := by simp
        _ ≤ ∑ j, p j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => hp0 j)
        _ = 1 := hp1
    have h2 : Real.logb 2 q ≤ q - 1 := by
      rw [Real.logb]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl2' : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hlog : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
      rw [div_le_iff₀ hl2]
      nlinarith
    linarith
