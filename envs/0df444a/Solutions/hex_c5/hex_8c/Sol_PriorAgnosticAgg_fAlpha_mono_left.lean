-- Prove2me | solution 1 for PriorAgnosticAgg.fAlpha_mono_left
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:38:37.167802+00:00
-- url     : https://prove2.me/submissions/eeb20e23-db52-451e-ab1c-360c13a97ae9

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma odds_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (1 - y) / y ≤ (1 - x) / x := by
  rw [div_le_div_iff₀ (by linarith) hx]; nlinarith

lemma interior_mono (α : ℝ) (hα : 0 < α) {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    1 / (1 + ((1 - x) / x) ^ α * ((1 - z) / z) ^ α) ≤ 1 / (1 + ((1 - y) / y) ^ α * ((1 - z) / z) ^ α) := by
  have hy0 : 0 < y := by linarith
  have hoy : 0 ≤ (1 - y) / y := div_nonneg (by linarith) hy0.le
  have hz : 0 ≤ ((1 - z) / z) ^ α := Real.rpow_nonneg (div_nonneg (by linarith) hz0.le) _
  have h1 : ((1 - y) / y) ^ α ≤ ((1 - x) / x) ^ α := Real.rpow_le_rpow hoy (odds_anti hx hxy) hα.le
  have h2 : 0 ≤ ((1 - y) / y) ^ α := Real.rpow_nonneg hoy _
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h1 hz]

lemma interior_lt_one (α : ℝ) {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    1 / (1 + ((1 - x) / x) ^ α * ((1 - z) / z) ^ α) ≤ 1 := by
  have : 0 ≤ ((1 - x) / x) ^ α * ((1 - z) / z) ^ α :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hx0.le) _)
      (Real.rpow_nonneg (div_nonneg (by linarith) hz0.le) _)
  rw [div_le_one (by linarith)]; linarith

lemma interior_nonneg (α : ℝ) {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    0 ≤ 1 / (1 + ((1 - x) / x) ^ α * ((1 - z) / z) ^ α) := by
  have : 0 ≤ ((1 - x) / x) ^ α * ((1 - z) / z) ^ α :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) hx0.le) _)
      (Real.rpow_nonneg (div_nonneg (by linarith) hz0.le) _)
  positivity

lemma fA_z0 (α x : ℝ) : fAlpha α x 0 = if 1 ≤ x then 1 / 2 else 0 := by
  unfold fAlpha
  by_cases h : 1 ≤ x
  · simp [h]
  · have : ¬ (1 ≤ x) := h
    simp [h, show ¬ ((x ≤ 0 ∧ (1:ℝ) ≤ 0)) by intro h'; linarith [h'.2]]

lemma fA_z1 (α x : ℝ) : fAlpha α x 1 = if x ≤ 0 then 1 / 2 else 1 := by
  unfold fAlpha
  by_cases h : x ≤ 0
  · simp [h]
  · simp [h, show ¬ (1 ≤ x ∧ (1:ℝ) ≤ 0) by intro h'; linarith [h'.2]]

lemma fA_int (α x z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    fAlpha α x z = if x ≤ 0 then 0 else if 1 ≤ x then 1 else
      1 / (1 + ((1 - x) / x) ^ α * ((1 - z) / z) ^ α) := by
  unfold fAlpha
  have c1 : ¬ ((x ≤ 0 ∧ 1 ≤ z) ∨ (1 ≤ x ∧ z ≤ 0)) := by
    intro h; rcases h with h | h <;> linarith [h.1, h.2]
  rw [if_neg c1]
  by_cases h0 : x ≤ 0
  · simp [h0]
  · by_cases h1 : 1 ≤ x
    · simp [h0, h1, not_le.2 hz0]
    · simp [h0, h1, not_le.2 hz0, not_le.2 hz1]

/-- The log-odds aggregator `f_α` (`α > 0`) is nondecreasing in the first report on `[0,1]²`. -/
theorem fAlpha_mono_left (α : ℝ) (hα : 0 < α) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) :
    fAlpha α x z ≤ fAlpha α y z := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy; obtain ⟨hz0, hz1⟩ := hz
  rcases eq_or_lt_of_le hz0 with hz | hz
  · subst hz; rw [fA_z0, fA_z0]
    split_ifs with h1 h2 h2 <;> norm_num; linarith
  rcases eq_or_lt_of_le hz1 with hz' | hz'
  · subst hz'; rw [fA_z1, fA_z1]
    split_ifs with h1 h2 h2 <;> norm_num; linarith
  rw [fA_int α x z hz hz', fA_int α y z hz hz']
  by_cases a0 : x ≤ 0
  · rw [if_pos a0]
    split_ifs with b0 b1
    · exact le_refl _
    · norm_num
    · exact interior_nonneg α (not_le.1 b0) (not_le.1 b1) hz hz'
  · have b0 : ¬ y ≤ 0 := fun h => a0 (le_trans hxy h)
    rw [if_neg a0, if_neg b0]
    by_cases b1 : 1 ≤ y
    · rw [if_pos b1]; split_ifs with a1
      · exact le_refl _
      · exact interior_lt_one α (not_le.1 a0) (not_le.1 a1) hz hz'
    · have a1 : ¬ 1 ≤ x := fun h => b1 (le_trans h hxy)
      rw [if_neg b1, if_neg a1]
      exact interior_mono α hα (not_le.1 a0) hxy (not_le.1 b1) hz hz'

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (hα : 0 < α) {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) :
    fAlpha α x z ≤ fAlpha α y z :=
  fAlpha_mono_left α hα hx hy hz hxy
