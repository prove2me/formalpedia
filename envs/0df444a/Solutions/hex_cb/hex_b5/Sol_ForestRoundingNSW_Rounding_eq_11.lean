-- Prove2me | solution 1 for ForestRoundingNSW.Rounding.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T09:16:15.295646+00:00
-- url     : https://prove2.me/submissions/0de4c1a5-14a1-4d13-9f9f-4df780d4af2d

import Mathlib
import Definitions.hex_2a.hex_eb.Def_ForestRoundingNSW_Rounding_BalancedRounding

open ForestRoundingNSW.Rounding

theorem solution (u w t : ℝ) (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ 2 * u) (ht0 : 0 < t)
    (ht1 : t < 1) :
    ((1 - t) * u + t * w) / (u ^ (1 - t) * w ^ t) ≤ (1 + t) / (2 : ℝ) ^ t ∧
    (1 + t) / (2 : ℝ) ^ t ≤ 2 / (Real.exp 1 * Real.log 2) ∧
    2 / (Real.exp 1 * Real.log 2) = C := by
  have hP : (0:ℝ) < (2:ℝ) ^ t := by positivity
  have hP2 : (2:ℝ) ^ t ≤ 1 + t := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (p := t) (by norm_num) ht0.le ht1.le
    norm_num at this; linarith
  refine ⟨?_, ?_, rfl⟩
  · set l := w / u with hl
    have hwl : w = u * l := by rw [hl]; field_simp
    have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hu]; linarith
    have hl2 : l ≤ 2 := by rw [hl, div_le_iff₀ hu]; linarith
    have hden : u ^ (1 - t) * w ^ t = u * l ^ t := by
      rw [hwl, Real.mul_rpow hu.le (by linarith), ← mul_assoc, ← Real.rpow_add hu]; norm_num
    have hconc := (Real.concaveOn_rpow ht0.le ht1.le).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
      (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (0:ℝ) ≤ 2 - l by linarith) (show (0:ℝ) ≤ l - 1 by linarith)
      (by ring)
    simp only [smul_eq_mul, Real.one_rpow] at hconc
    have harg : (2 - l) * 1 + (l - 1) * 2 = l := by ring
    rw [harg] at hconc
    have hlt : 0 < l ^ t := by positivity
    rw [hden, div_le_div_iff₀ (by positivity) hP, hwl]
    have key : (1 - t + t * l) * (2:ℝ) ^ t ≤ (1 + t) * l ^ t := by
      have h3 : (1 - t + t * l) * (2:ℝ) ^ t ≤ (1 + t) * ((2 - l) * 1 + (l - 1) * (2:ℝ) ^ t) := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 - l by linarith) (show (0:ℝ) ≤ 1 + t - (2:ℝ)^t by linarith)]
      calc _ ≤ _ := h3
        _ ≤ (1 + t) * l ^ t := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left key hu.le]
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_div_iff₀ hP (by positivity)]
    have h := Real.add_one_le_exp ((1 + t) * Real.log 2 - 1)
    have he : Real.exp ((1 + t) * Real.log 2 - 1) * Real.exp 1 = 2 * (2:ℝ) ^ t := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [show (1 + t) * Real.log 2 - 1 + 1 = Real.log 2 + Real.log 2 * t by ring, Real.exp_add,
        Real.exp_log (by norm_num)]
    have hepos := Real.exp_pos 1
    nlinarith [mul_le_mul_of_nonneg_right h hepos.le]
