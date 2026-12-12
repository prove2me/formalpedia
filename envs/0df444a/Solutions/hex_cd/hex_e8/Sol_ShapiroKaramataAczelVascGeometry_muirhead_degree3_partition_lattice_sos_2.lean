-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.muirhead_degree3_partition_lattice_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:17:07.703838+00:00
-- url     : https://prove2.me/submissions/40f6265c-e19d-46e0-aedc-6adb78ab73ef

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_96.hex_78.Thm_ShapiroKaramataAczelVascGeometry_mul_pos_eq_zero_right
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m300 := 2 * (x ^ 3 + y ^ 3 + z ^ 3);
    let m210 := x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2;
    let m111 := 6 * x * y * z;
    m300 - m210 = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 ∧
    m210 ≤ m300 ∧
    (m300 = m210 ↔ x = y ∧ y = z) ∧
    m210 - m111 = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ∧
    m111 ≤ m210 ∧
    (m210 = m111 ↔ x = y ∧ y = z) := by
  dsimp only
  have hid1 : 2 * (x ^ 3 + y ^ 3 + z ^ 3)
        - (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2)
      = (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 := by grind
  have hid2 : (x ^ 2 * y + x * y ^ 2 + y ^ 2 * z + y * z ^ 2 + z ^ 2 * x + z * x ^ 2) - 6 * x * y * z
      = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by grind
  have a1 : 0 ≤ (x + y) * (x - y) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have a2 : 0 ≤ (y + z) * (y - z) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have a3 : 0 ≤ (z + x) * (z - x) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b1 : 0 ≤ x * (y - z) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b2 : 0 ≤ y * (z - x) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have b3 : 0 ≤ z * (x - y) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  refine ⟨hid1, by omega, ?_, hid2, by omega, ?_⟩
  · constructor
    · intro heq
      have e1 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) (by omega : (x + y) * (x - y) ^ 2 = 0))
      have e2 := sq_eq_zero_int (mul_pos_eq_zero_right (by omega) (by omega : (y + z) * (y - z) ^ 2 = 0))
      omega
    · rintro ⟨rfl, rfl⟩; grind
  · constructor
    · intro heq
      have e1 := sq_eq_zero_int (mul_pos_eq_zero_right hx (by omega : x * (y - z) ^ 2 = 0))
      have e2 := sq_eq_zero_int (mul_pos_eq_zero_right hz (by omega : z * (x - y) ^ 2 = 0))
      omega
    · rintro ⟨rfl, rfl⟩; grind
