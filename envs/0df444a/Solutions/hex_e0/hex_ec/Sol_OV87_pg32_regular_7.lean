-- Prove2me | solution 1 for OV87.pg32_regular_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:29:32.351584+00:00
-- url     : https://prove2.me/submissions/e1d7f91b-ba58-4192-96be-29a750f84e01

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    (List.range 15).all (fun i => popcount15 (incMask i) == 7) = true := by
  decide
