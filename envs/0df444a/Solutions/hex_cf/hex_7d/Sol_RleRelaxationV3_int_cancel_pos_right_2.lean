-- Prove2me | solution 2 for RleRelaxationV3.int_cancel_pos_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:02:30.492089+00:00
-- url     : https://prove2.me/submissions/70cbd428-5086-4ec3-b81d-a4ffc91916f4

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos

open RleRelaxationV3

theorem solution (a c : Int) (hc : 0 < c) (h : a * c = 0) : a = 0 := by
  by_cases hgt : 0 < a
  · have := int_mul_pos hgt hc; omega
  · by_cases hlt : 0 < -a
    · have hp := int_mul_pos hlt hc
      have he : (-a) * c = -(a * c) := by grind
      omega
    · omega
