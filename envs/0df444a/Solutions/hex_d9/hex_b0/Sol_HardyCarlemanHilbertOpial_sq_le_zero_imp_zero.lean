-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sq_le_zero_imp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:47:02.418975+00:00
-- url     : https://prove2.me/submissions/548af3fc-14f5-463a-bdfe-ec37b9410a90

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution {x : Int} (h : x ^ 2 ≤ 0) : x = 0 := by
  nlinarith [sq_nonneg x, sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))]
