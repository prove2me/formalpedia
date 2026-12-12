-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.nesbitt_n3_exact_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:15:14.346092+00:00
-- url     : https://prove2.me/submissions/363884ee-2bb2-45ec-b105-429efdabd92c

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_96.hex_78.Thm_ShapiroKaramataAczelVascGeometry_mul_pos_eq_zero_right
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 ∧
    3 * (a + b) * (b + c) * (c + a)
      ≤ 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c)) ∧
    (2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        = 3 * (a + b) * (b + c) * (c + a) ↔ a = b ∧ b = c) := by
  have hid : 2 * (a * (a + b) * (c + a) + b * (b + c) * (a + b) + c * (c + a) * (b + c))
        - 3 * (a + b) * (b + c) * (c + a)
      = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by grind
  have h1 : 0 ≤ (a + b) * (a - b) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h2 : 0 ≤ (b + c) * (b - c) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h3 : 0 ≤ (c + a) * (c - a) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have z1 : (a + b) * (a - b) ^ 2 = 0 := by omega
    have z2 : (b + c) * (b - c) ^ 2 = 0 := by omega
    have e1 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) z1)
    have e2 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) z2)
    omega
  · rintro ⟨rfl, rfl⟩; grind
