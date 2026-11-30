-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_union_bound_series_lt_four
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:02.679387+00:00
-- url     : https://prove2.me/submissions/4a7cf9ce-8645-4efa-867e-1847c0a0767a

import Mathlib
import Theorems.hex_f8.hex_ce.Thm_FoundationsML_ModelSelection_cv_union_bound_weight

open Real

open FoundationsML.ModelSelection in
theorem solution (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' k : ℕ, 2 * Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        π ^ 2 / 3 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ∧
      π ^ 2 / 3 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) < 4 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) := by
  set E := Real.exp (-(2 * (n : ℝ) * ε ^ 2)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  -- the shifted zeta series
  have hz : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa [Finset.sum_range_one] using h
  have hg : HasSum (fun k : ℕ => 2 * E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) (2 * E * (π ^ 2 / 6)) :=
    hz.mul_left (2 * E)
  have hbound : ∀ k : ℕ,
      2 * Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        2 * E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have h := cv_union_bound_weight n hn (k + 1) (by omega) ε hε
    push_cast at h
    rw [← hE] at h
    have e : 2 * E * (1 / ((k : ℝ) + 1) ^ 2) = 2 * (E / ((k : ℝ) + 1) ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have hnn : ∀ k : ℕ, 0 ≤
      2 * Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) :=
    fun k => by positivity
  have hsum : Summable (fun k : ℕ =>
      2 * Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2))) :=
    Summable.of_nonneg_of_le hnn hbound hg.summable
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑' k : ℕ, 2 * E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
          hsum.tsum_le_tsum hbound hg.summable
      _ = 2 * E * (π ^ 2 / 6) := hg.tsum_eq
      _ = π ^ 2 / 3 * E := by ring
  · have hpi : π ^ 2 < 12 := by
      have h1 := Real.pi_lt_d2
      have h0 := Real.pi_pos
      nlinarith
    have : π ^ 2 / 3 < 4 := by linarith
    exact mul_lt_mul_of_pos_right this hEpos
