-- Prove2me | solution 2 for OV87.pg32_flag_cut13_destroys_all_6doms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:51:51.024364+00:00
-- url     : https://prove2.me/submissions/cae6049f-b16c-42de-a650-3ee9f34c6f68

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution : no4DomAfterCut13 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
