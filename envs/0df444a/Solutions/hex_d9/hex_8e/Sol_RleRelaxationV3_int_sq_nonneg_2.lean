-- Prove2me | solution 2 for RleRelaxationV3.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:02:07.211745+00:00
-- url     : https://prove2.me/submissions/42d30984-4ff4-4742-8141-1c9d0764be30

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn

open RleRelaxationV3

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact int_mul_nn h h
  · have h' : 0 ≤ -a := by omega
    have hnn := int_mul_nn h' h'
    have he : (-a) * (-a) = a * a := by grind
    omega
