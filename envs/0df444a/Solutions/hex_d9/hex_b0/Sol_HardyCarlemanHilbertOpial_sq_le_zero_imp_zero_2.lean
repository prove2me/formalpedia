-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sq_le_zero_imp_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:40:47.42198+00:00
-- url     : https://prove2.me/submissions/7ea48cd9-54a7-4033-bc9d-1364849b4ee8

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {x : Int} (h : x ^ 2 ≤ 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · by_cases hp : 0 < x
    · have hmul : 0 < x * x := Int.mul_pos hp hp
      have hsq : x ^ 2 = x * x := by grind
      omega
    · have hneg : 0 < -x := by omega
      have hmul : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
      have hsq : x ^ 2 = (-x) * (-x) := by grind
      omega
