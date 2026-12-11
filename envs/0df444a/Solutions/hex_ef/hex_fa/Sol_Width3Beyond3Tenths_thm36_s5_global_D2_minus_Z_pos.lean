-- Prove2me | solution 1 for Width3Beyond3Tenths.thm36_s5_global_D2_minus_Z_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:29:29.078326+00:00
-- url     : https://prove2.me/submissions/386f2661-3811-4944-8276-01cd34fbb31b

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_15.hex_96.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_left
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right

open Width3Beyond3Tenths

theorem solution
    (S d u : Int) (hS : 0 < S) (hd0 : 0 ≤ d) (hd : 50000 * d ≤ 15221 * S) (hu1 : u ≤ S) :
    0 < (S - 2 * d) * S - d * u := by
  have h1 : d * u ≤ d * S := int_mul_le_mul_nonneg_left hd0 hu1
  have h2 : 50000 * (d * S) ≤ 15221 * (S * S) := by
    have := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) hd
    rw [Int.mul_assoc, Int.mul_assoc] at this; exact this
  have hSS : 0 < S * S := Int.mul_pos hS hS
  rw [Int.sub_mul, Int.mul_assoc 2 d S]
  omega
