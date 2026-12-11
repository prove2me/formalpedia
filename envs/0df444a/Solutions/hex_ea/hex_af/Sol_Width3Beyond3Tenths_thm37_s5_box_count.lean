-- Prove2me | solution 1 for Width3Beyond3Tenths.thm37_s5_box_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:30:14.619785+00:00
-- url     : https://prove2.me/submissions/f904c454-4f44-4f51-a371-d3d79dcec90e

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : (qtreeLeaves s5Tree).length = 25 := by
  decide +kernel
