-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.am_gm_int_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:42:17.340542+00:00
-- url     : https://prove2.me/submissions/6992805f-ca0d-4fe0-b30c-c9b59ee74921

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_01.hex_bb.Thm_HardyCarlemanHilbertOpial_sq_nonneg_int

open HardyCarlemanHilbertOpial

theorem solution (a b N : Int) (hsum : a + b = N) :
    4 * a * b ≤ if N % 2 = 0 then N ^ 2 else N ^ 2 - 1 := by
  have hid : 4 * a * b = N ^ 2 - (a - b) ^ 2 := by grind
  split
  · have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg_int (a - b)
    omega
  · have hab_ne : a ≠ b := by omega
    have hge1 : 1 ≤ (a - b) ^ 2 := by
      by_cases h : a < b
      · have h1 : 1 ≤ b - a := by omega
        have hmul : 1 ≤ (b - a) * (b - a) := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hsq : (a - b) ^ 2 = (b - a) * (b - a) := by grind
        omega
      · have h1 : 1 ≤ a - b := by omega
        have hmul : 1 ≤ (a - b) * (a - b) := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hsq : (a - b) ^ 2 = (a - b) * (a - b) := by grind
        omega
    omega
