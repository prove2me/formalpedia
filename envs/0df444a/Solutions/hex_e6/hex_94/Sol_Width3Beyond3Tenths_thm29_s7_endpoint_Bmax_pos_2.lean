-- Prove2me | solution 2 for Width3Beyond3Tenths.thm29_s7_endpoint_Bmax_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:27:33.104121+00:00
-- url     : https://prove2.me/submissions/bd694714-d7d7-452f-89b9-927a0f383574

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_15.hex_96.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_left
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right
import Theorems.hex_31.hex_c2.Thm_Width3Beyond3Tenths_mul_left_comm
import Theorems.hex_28.hex_57.Thm_Width3Beyond3Tenths_mul_scale_const

open Width3Beyond3Tenths

theorem solution
    (S d q : Int) (hS : 0 < S) (hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    0 < (2 * S - 5 * d + q) * (S - q + d) - 2 * d * (S - q) := by
  have hE : (2 * S - 5 * d + q) * (S - q + d) - 2 * d * (S - q) =
      (2 * S * S - 5 * d * S - 5 * d * d) + q * (8 * d - S - q) := by
    have a1 : (2 * S - 5 * d + q) * (S - q + d) =
        (2 * S - 5 * d) * (S - q + d) + q * (S - q + d) := Int.add_mul _ _ _
    have a2 : (2 * S - 5 * d) * (S - q + d) =
        2 * S * (S - q + d) - 5 * d * (S - q + d) := Int.sub_mul _ _ _
    have a3 : 2 * S * (S - q + d) = 2 * S * S - 2 * S * q + 2 * S * d := by
      rw [Int.mul_add, Int.mul_sub]
    have a4 : 5 * d * (S - q + d) = 5 * d * S - 5 * d * q + 5 * d * d := by
      rw [Int.mul_add, Int.mul_sub]
    have a5 : q * (S - q + d) = q * S - q * q + q * d := by
      rw [Int.mul_add, Int.mul_sub]
    have a6 : 2 * d * (S - q) = 2 * d * S - 2 * d * q := Int.mul_sub _ _ _
    have a7 : q * (8 * d - S - q) = 8 * (q * d) - q * S - q * q := by
      rw [Int.mul_sub, Int.mul_sub, mul_left_comm q 8 d]
    have c1 : 2 * S * q = 2 * (q * S) := by rw [Int.mul_assoc, Int.mul_comm S q]
    have c2 : 2 * S * d = 2 * (d * S) := by rw [Int.mul_assoc, Int.mul_comm S d]
    have c3 : 5 * d * q = 5 * (q * d) := by rw [Int.mul_assoc, Int.mul_comm d q]
    have c4 : 2 * d * q = 2 * (q * d) := by rw [Int.mul_assoc, Int.mul_comm d q]
    have c5 : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
    have c6 : 5 * d * S = 5 * (d * S) := Int.mul_assoc 5 d S
    have c7 : 5 * d * d = 5 * (d * d) := Int.mul_assoc 5 d d
    have c8 : 2 * d * S = 2 * (d * S) := Int.mul_assoc 2 d S
    omega
  have hd0 : 0 ≤ d := by omega
  have hSS : 0 < S * S := Int.mul_pos hS hS
  have hq0_pos : 0 < 2 * S * S - 5 * d * S - 5 * d * d := by
    have h5d : 10000 * (d * S) ≤ 3045 * (S * S) := by
      have := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) hd
      rw [Int.mul_assoc, Int.mul_assoc] at this; exact this
    have hsq : (10000 * d) * (10000 * d) ≤ (3045 * S) * (3045 * S) :=
      Int.le_trans (int_mul_le_mul_nonneg_left (by omega : 0 ≤ 10000 * d) hd)
                   (int_mul_le_mul_nonneg_right (by omega : 0 ≤ 3045 * S) hd)
    rw [mul_scale_const 10000 10000 d d, mul_scale_const 3045 3045 S S] at hsq
    have c5 : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
    have c6 : 5 * d * S = 5 * (d * S) := Int.mul_assoc 5 d S
    have c7 : 5 * d * d = 5 * (d * d) := Int.mul_assoc 5 d d
    omega
  have hqd_pos : 0 < 2 * S * S - 6 * d * S + 2 * d * d := by
    have h6d : 10000 * (d * S) ≤ 3045 * (S * S) := by
      have := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) hd
      rw [Int.mul_assoc, Int.mul_assoc] at this; exact this
    have hdd : 0 ≤ d * d := Int.mul_nonneg hd0 hd0
    have c5 : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
    have c6 : 6 * d * S = 6 * (d * S) := Int.mul_assoc 6 d S
    have c7 : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    omega
  by_cases hsign : 0 ≤ 8 * d - S - q
  · have := Int.mul_nonneg hq0 hsign
    omega
  · have hstep2 : q * (7 * d - S) ≤ q * (8 * d - S - q) := int_mul_le_mul_nonneg_left hq0 (by omega)
    have hprod : 0 ≤ (d - q) * (S - 7 * d) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (d - q) * (S - 7 * d) = d * S - d * (7 * d) - q * S + q * (7 * d) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : d * (7 * d - S) = d * (7 * d) - d * S := Int.mul_sub _ _ _
    have e3 : q * (7 * d - S) = q * (7 * d) - q * S := Int.mul_sub _ _ _
    have e4 : d * (7 * d) = 7 * (d * d) := mul_left_comm d 7 d
    have c5 : 2 * S * S = 2 * (S * S) := Int.mul_assoc 2 S S
    have c6 : 5 * d * S = 5 * (d * S) := Int.mul_assoc 5 d S
    have c7 : 5 * d * d = 5 * (d * d) := Int.mul_assoc 5 d d
    have c8 : 6 * d * S = 6 * (d * S) := Int.mul_assoc 6 d S
    have c9 : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    omega
