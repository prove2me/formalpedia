-- Prove2me | solution 1 for NSWUGHard.Obj.nsw_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:34.411494+00:00
-- url     : https://prove2.me/submissions/94516b6b-5dc2-40f1-b8c0-01441726559e

import Mathlib

noncomputable section
open Classical

theorem solution (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ((81 / 65 : ℝ) ^ ((1 : ℝ) / 3) - ε₀) *
          ((1 / (ε : ℝ) + 1 + ε) ^ ((2 : ℝ) / 3) * (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3)) ≤
        (1 / (ε : ℝ)) ^ ((2 : ℝ) / 3) * (3 * (1 - (ε : ℝ))) ^ ((1 : ℝ) / 3) := by
  set c : ℝ := (81 / 65 : ℝ) ^ ((1 : ℝ) / 3)
  let F : ℝ → ℝ := fun x => (c - ε₀) * ((1 + x + x ^ 2) ^ ((2 : ℝ) / 3) *
      (3 * (65 / 81 + 3 * x)) ^ ((1 : ℝ) / 3)) - (3 * (1 - x)) ^ ((1 : ℝ) / 3)
  have hFc : Continuous F := by
    apply Continuous.sub
    · apply Continuous.mul continuous_const
      apply Continuous.mul
      · exact (by fun_prop : Continuous fun x : ℝ => 1 + x + x ^ 2).rpow_const
          (fun _ => Or.inr (by norm_num))
      · exact (by fun_prop : Continuous fun x : ℝ => 3 * (65 / 81 + 3 * x)).rpow_const
          (fun _ => Or.inr (by norm_num))
    · exact (by fun_prop : Continuous fun x : ℝ => 3 * (1 - x)).rpow_const
        (fun _ => Or.inr (by norm_num))
  have hF0 : F 0 < 0 := by
    simp only [F]
    have h1 : (1 + (0 : ℝ) + 0 ^ 2) ^ ((2 : ℝ) / 3) = 1 := by norm_num
    have h2 : (3 * (65 / 81 + 3 * (0 : ℝ))) ^ ((1 : ℝ) / 3) =
        (3 : ℝ) ^ ((1 : ℝ) / 3) * (65 / 81 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : (3 * (1 - (0 : ℝ))) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
    have hc : c * (65 / 81 : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
      simp only [c]; rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2, h3]
    have hp3 : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hp65 : 0 < (65 / 81 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have : (c - ε₀) * (1 * ((3 : ℝ) ^ ((1 : ℝ) / 3) * (65 / 81 : ℝ) ^ ((1 : ℝ) / 3))) -
        (3 : ℝ) ^ ((1 : ℝ) / 3) = -(ε₀ * (65 / 81 : ℝ) ^ ((1 : ℝ) / 3)) * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
      linear_combination (3 : ℝ) ^ ((1 : ℝ) / 3) * hc
    rw [this]
    have : 0 < ε₀ * (65 / 81 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  have hopen : IsOpen (F ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hFc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hF0
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min hr (by norm_num : (0 : ℝ) < 1 / 2))
  have hqr : (q : ℝ) < r := lt_of_lt_of_le hq1 (min_le_left _ _)
  have hq2 : (q : ℝ) < 1 / 2 := lt_of_lt_of_le hq1 (min_le_right _ _)
  have hq2' : q ≤ 1 / 2 := by
    have h : (q : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  refine ⟨q, by exact_mod_cast hq0, hq2', ?_⟩
  have hFq : F q < 0 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hqr
  simp only [F] at hFq
  set e : ℝ := (q : ℝ)
  have he0 : 0 < e := hq0
  have hsplit : (1 / e + 1 + e) ^ ((2 : ℝ) / 3) =
      (1 / e) ^ ((2 : ℝ) / 3) * (1 + e + e ^ 2) ^ ((2 : ℝ) / 3) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [hsplit]
  have hA : 0 < (1 / e) ^ ((2 : ℝ) / 3) := by positivity
  have : (c - ε₀) * ((1 / e) ^ ((2 : ℝ) / 3) * (1 + e + e ^ 2) ^ ((2 : ℝ) / 3) *
      (3 * (65 / 81 + 3 * e)) ^ ((1 : ℝ) / 3)) =
      (1 / e) ^ ((2 : ℝ) / 3) * ((c - ε₀) * ((1 + e + e ^ 2) ^ ((2 : ℝ) / 3) *
      (3 * (65 / 81 + 3 * e)) ^ ((1 : ℝ) / 3))) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ hA.le
  linarith
