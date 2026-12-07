-- Prove2me | solution 1 for OV87.pg32_comp_no_dom_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:32:01.185831+00:00
-- url     : https://prove2.me/submissions/1d5d72b5-2927-43d9-a989-40879f69b4b1

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution : no5DomCompPG32 = true := by
  decide
