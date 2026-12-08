-- Prove2me | solution 1 for FoxmanQFT.fact_E_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:22:00.066609+00:00
-- url     : https://prove2.me/submissions/1e355222-224d-4811-a811-903a6607f41e

import Mathlib

theorem solution (a b Δa Δb δa δb : ℝ) (ha : 0 < a) (hb : 0 < b) (hΔb : Δb < b)
    (hδa : |δa| ≤ Δa) (hδb : |δb| ≤ Δb) :
    |(a + δa) / (b + δb) - a / b| ≤ |(a * Δb + b * Δa) / (b * (b - Δb))| := by
  have hΔa0 : 0 ≤ Δa := le_trans (abs_nonneg _) hδa
  have hΔb0 : 0 ≤ Δb := le_trans (abs_nonneg _) hδb
  have hpos : 0 < b - Δb := by linarith
  have hD : b - Δb ≤ b + δb := by
    have := (abs_le.mp hδb).1
    linarith
  have hDpos : 0 < b + δb := lt_of_lt_of_le hpos hD
  have key : (a + δa) / (b + δb) - a / b = (b * δa - a * δb) / (b * (b + δb)) := by
    field_simp
    ring
  have num : |b * δa - a * δb| ≤ a * Δb + b * Δa := by
    calc |b * δa - a * δb| ≤ |b * δa| + |a * δb| := abs_sub _ _
      _ = b * |δa| + a * |δb| := by rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos ha]
      _ ≤ b * Δa + a * Δb := by gcongr
      _ = a * Δb + b * Δa := by ring
  have hR : 0 ≤ a * Δb + b * Δa := add_nonneg (mul_nonneg ha.le hΔb0) (mul_nonneg hb.le hΔa0)
  rw [key, abs_div, abs_div, abs_of_pos (mul_pos hb hDpos), abs_of_pos (mul_pos hb hpos),
    abs_of_nonneg hR]
  exact div_le_div₀ hR num (mul_pos hb hpos)
    (mul_le_mul_of_nonneg_left hD hb.le)
