-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_rate_lower_bound_asymptotic_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:00:14.189628+00:00
-- url     : https://prove2.me/submissions/60262dc1-f6ea-4940-ab3a-b5219a62bc36

import Mathlib

open Real

theorem solution (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ δ : ℝ, 0 < δ →
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * n * δ ^ 2)) ≤ Real.exp (-(δ ^ (-α) / 2)) →
      c' * (n : ℝ) ^ (-(1 / (2 + α))) ≤ δ := by
  set a : ℝ := α / (2 + α) with ha
  have ha0 : 0 < a := by positivity
  set c' : ℝ := min (1 / 4) ((4 : ℝ) ^ (-(1 / α))) with hc'
  have hc'0 : 0 < c' := lt_min (by norm_num) (by positivity)
  have hc'1 : c' ≤ 1 / 4 := min_le_left _ _
  -- c'^(-α) ≥ 4
  have hc'α : 4 ≤ c' ^ (-α) := by
    have h1 : c' ≤ (4 : ℝ) ^ (-(1 / α)) := min_le_right _ _
    have h2 : ((4 : ℝ) ^ (-(1 / α))) ^ (-α) ≤ c' ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hc'0 h1 (by linarith)
    rw [← Real.rpow_mul (by norm_num), show -(1 / α) * -α = 1 by field_simp, Real.rpow_one] at h2
    exact h2
  set K : ℝ := 1 / a + |Real.log c| + 1 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    have h1 := abs_nonneg (Real.log c)
    have h2 : 0 < 1 / a := by positivity
    linarith
  refine ⟨c', hc'0, ⌈K ^ (2 / a)⌉₊ + 1, fun n hn δ hδ hyp => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hnK : K ≤ (n : ℝ) ^ (a / 2) := by
    have h1 : K ^ (2 / a) ≤ n := by
      have := Nat.le_ceil (K ^ (2 / a))
      have : (⌈K ^ (2 / a)⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈K ^ (2 / a)⌉₊ ≤ n by omega)
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ a / 2)
    rwa [← Real.rpow_mul (by linarith), show 2 / a * (a / 2) = 1 by field_simp, Real.rpow_one] at h2
  by_contra hlt
  push Not at hlt
  set u : ℝ := (n : ℝ) ^ (-(1 / (2 + α))) with hu
  have hu0 : 0 < u := by positivity
  set v : ℝ := (n : ℝ) ^ a with hv
  -- δ^(-α) > c'^(-α) v
  have hδα : c' ^ (-α) * v < δ ^ (-α) := by
    have h1 : δ ^ (-α) > (c' * u) ^ (-α) :=
      Real.rpow_lt_rpow_of_neg hδ hlt (by linarith)
    rw [Real.mul_rpow hc'0.le hu0.le, hu, ← Real.rpow_mul hnpos.le] at h1
    rw [hv, ha]
    convert h1 using 3
    field_simp
  -- n δ² < c'^2 v
  have hnδ : (n : ℝ) * δ ^ 2 < c' ^ 2 * v := by
    have h1 : δ ^ 2 < (c' * u) ^ 2 := by gcongr
    have hnu : (n : ℝ) * u ^ 2 = v := by
      rw [hu, hv, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos, ha]; congr 1; push_cast; field_simp; ring
    calc (n : ℝ) * δ ^ 2 < n * (c' * u) ^ 2 := by gcongr
      _ = c' ^ 2 * (n * u ^ 2) := by ring
      _ = c' ^ 2 * v := by rw [hnu]
  -- take logs of the hypothesis
  have hlog : Real.log c - (1 / 2) * Real.log n - 4 * n * δ ^ 2 ≤ -(δ ^ (-α) / 2) := by
    have hpos : 0 < c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * n * δ ^ 2)) := by positivity
    have := Real.log_le_log hpos hyp
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul hc.ne' (by positivity), Real.log_rpow hnpos] at this
    linarith
  -- log n ≤ (2/a) n^(a/2)
  have hlogn : Real.log n ≤ 2 / a * (n : ℝ) ^ (a / 2) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnpos (a / 2))
    rw [Real.log_rpow hnpos] at this
    have h3 : Real.log n = 2 / a * (a / 2 * Real.log n) := by field_simp
    rw [h3]; gcongr; linarith
  have hw1 : 1 ≤ (n : ℝ) ^ (a / 2) := Real.one_le_rpow hn1 (by positivity)
  have hvv : v = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) := by
    rw [hv, ← Real.rpow_add hnpos]; ring_nf
  have hv0 : 0 ≤ v := by positivity
  have hfin : (1 / 2) * Real.log n - Real.log c < 7 / 4 * v := by
    have hw := (n : ℝ) ^ (a / 2)
    have e1 : (1 / 2) * Real.log n ≤ 1 / a * (n : ℝ) ^ (a / 2) := by
      have : 1 / 2 * (2 / a * (n : ℝ) ^ (a / 2)) = 1 / a * (n : ℝ) ^ (a / 2) := by ring
      linarith
    have e2 : -Real.log c ≤ |Real.log c| := neg_le_abs _
    have e3 : (1 / a + |Real.log c| + 1) * (n : ℝ) ^ (a / 2) ≤ v := by
      rw [hvv]; exact mul_le_mul_of_nonneg_right hnK (by positivity)
    have e4 : |Real.log c| ≤ |Real.log c| * (n : ℝ) ^ (a / 2) :=
      le_mul_of_one_le_right (abs_nonneg _) hw1
    nlinarith
  have hc4 : 4 * c' ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith
