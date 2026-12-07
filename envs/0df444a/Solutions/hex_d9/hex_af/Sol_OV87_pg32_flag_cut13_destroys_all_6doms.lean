-- Prove2me | solution 1 for OV87.pg32_flag_cut13_destroys_all_6doms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:31:31.647145+00:00
-- url     : https://prove2.me/submissions/8d447e0a-924f-4e55-af70-8bfb3056e437

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution : no4DomAfterCut13 = true := by
  decide
