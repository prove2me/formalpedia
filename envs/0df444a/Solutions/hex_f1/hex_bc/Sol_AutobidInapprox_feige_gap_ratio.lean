-- Prove2me | solution 1 for AutobidInapprox.feige_gap_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:26.572987+00:00
-- url     : https://prove2.me/submissions/92e303f7-efe6-4867-b22a-2272d64c18c1

import Mathlib

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
      (Real.exp 1 / (Real.exp 1 - 1) - ε) * (1 - Real.exp (-1) + δ) ≤ 1 ∧
      (2 * Real.exp 1 / (2 * Real.exp 1 - 1) - ε) * (2 - Real.exp (-1) + δ) ≤ 2 := by
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
  have hinv : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  set e := Real.exp 1 with hedef
  set a := 1 - Real.exp (-1) with hadef
  have ha : a = (e - 1) / e := by rw [hadef, hinv]; field_simp
  have he0 : 0 < e := by linarith
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) he0
  have ha1 : a < 1 := by rw [ha, div_lt_one he0]; linarith
  have hr1 : e / (e - 1) = 1 / a := by rw [ha]; field_simp
  set b := 2 - Real.exp (-1) with hbdef
  have hb : b = 1 + a := by rw [hbdef, hadef]; ring
  have hr2 : 2 * e / (2 * e - 1) = 2 / b := by
    rw [hb, ha]; field_simp; ring
  refine ⟨ε * a ^ 2, by positivity, fun δ hδ0 hδ => ⟨?_, ?_⟩⟩
  · rw [hr1]
    have key : (1 / a - ε) * (a + δ) = 1 + δ / a - ε * a - ε * δ := by field_simp; ring
    rw [key]
    have : δ / a ≤ ε * a := by rw [div_le_iff₀ ha0]; nlinarith
    nlinarith [mul_nonneg hε.le hδ0]
  · rw [hr2]
    have hb0 : 0 < b := by rw [hb]; linarith
    have key : (2 / b - ε) * (b + δ) = 2 + 2 * δ / b - ε * b - ε * δ := by field_simp; ring
    rw [key]
    have : 2 * δ / b ≤ ε * b := by
      rw [div_le_iff₀ hb0]
      have h1 : a ^ 2 ≤ b ^ 2 / 2 := by rw [hb]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
    nlinarith [mul_nonneg hε.le hδ0]
