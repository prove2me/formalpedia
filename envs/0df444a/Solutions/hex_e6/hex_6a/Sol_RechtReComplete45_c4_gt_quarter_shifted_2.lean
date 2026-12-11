-- Prove2me | solution 2 for RechtReComplete45.c4_gt_quarter_shifted
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:27:02.533384+00:00
-- url     : https://prove2.me/submissions/500598a8-d180-40aa-baa1-2c00aead8acf

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (y : Int) :
    4 * c4Num (4 + y) - c4Den (4 + y) =
      96080 + y * (164112 + y * (111732 + y * (37904 + y * (6408 + y * 432)))) := by
  unfold c4Den c4Num
  grind
