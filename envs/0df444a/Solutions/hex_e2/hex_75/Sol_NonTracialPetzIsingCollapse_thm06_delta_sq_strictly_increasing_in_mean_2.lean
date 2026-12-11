-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm06_delta_sq_strictly_increasing_in_mean
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:56:29.17023+00:00
-- url     : https://prove2.me/submissions/974414ea-44ce-4047-8742-93854222a4ce

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (h0 m1 m2 : Int)
    (hh0 : h0 > 0) (h1 : h0 ≤ m1) (h12 : m1 < m2) :
    m1 * (m2 - h0) * (m2 - h0) - m2 * (m1 - h0) * (m1 - h0) > 0 := by
  have hident : m1 * (m2 - h0) * (m2 - h0) - m2 * (m1 - h0) * (m1 - h0)
      = (m2 - m1) * (m1 * m2 - h0 * h0) := by grind
  rw [hident]
  have hm12 : m1 * m2 > h0 * h0 := by
    have hle : h0 * h0 ≤ m1 * h0 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have hlt : m1 * h0 < m1 * m2 := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  exact Int.mul_pos (by omega) (by omega)
