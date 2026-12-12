-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.rado_incremental_amgm_n3_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:05:59.678182+00:00
-- url     : https://prove2.me/submissions/95a50681-8efb-4c31-ae32-15007a1d3d4e

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2 = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) ∧
    3 * x ^ 2 * y ^ 2 * z ^ 2 ≤ z ^ 6 + 2 * x ^ 3 * y ^ 3 ∧
    (z ^ 6 + 2 * x ^ 3 * y ^ 3 = 3 * x ^ 2 * y ^ 2 * z ^ 2 ↔ z ^ 2 = x * y) := by
  have hid : z ^ 6 + 2 * x ^ 3 * y ^ 3 - 3 * x ^ 2 * y ^ 2 * z ^ 2
      = (z ^ 2 - x * y) ^ 2 * (z ^ 2 + 2 * x * y) := by grind
  have hxy : 0 < x * y := Int.mul_pos hx hy
  have hz2 : 0 < z ^ 2 := by
    have hsq : z ^ 2 = z * z := by grind
    rw [hsq]
    exact Int.mul_pos hz hz
  have hfac : 0 < z ^ 2 + 2 * x * y := by
    have h2 : 2 * x * y = 2 * (x * y) := by grind
    omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (z ^ 2 - x * y)) (by omega : 0 ≤ z ^ 2 + 2 * x * y)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (z ^ 2 - x * y) ^ 2 = 0 := by
      by_cases h0 : (z ^ 2 - x * y) ^ 2 = 0
      · exact h0
      · have hp : 0 < (z ^ 2 - x * y) ^ 2 := by have := sq_nonneg_int (z ^ 2 - x * y); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq; rw [heq] at hid; grind
