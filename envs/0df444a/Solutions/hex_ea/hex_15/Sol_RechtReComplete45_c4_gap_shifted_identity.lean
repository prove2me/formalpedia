-- Prove2me | solution 1 for RechtReComplete45.c4_gap_shifted_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:58:18.050496+00:00
-- url     : https://prove2.me/submissions/dfb00502-a195-4ed1-b7e8-54bc61dcff66

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (y : Int) :
    c4Den (4 + y) - c4Num (4 + y) =
      2224 + y * (20208 + y * (31116 + y * (20656 + y * (6984 + y * (1188 + y * 81))))) := by
  unfold c4Den c4Num
  grind
