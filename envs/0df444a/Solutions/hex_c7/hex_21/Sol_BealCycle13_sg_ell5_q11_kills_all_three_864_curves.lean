-- Prove2me | solution 1 for BealCycle13.sg_ell5_q11_kills_all_three_864_curves
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:40:50.494411+00:00
-- url     : https://prove2.me/submissions/67140a90-114f-42e0-b051-2e7d383ac80d

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution :
    absTraceSW 3 2 11 = 1 ∧
    absTraceSW 8 6 11 = 3 ∧
    absTraceSW 9 4 11 = 6 ∧
    absTraceSW 2 6 11 = 2 ∧
    checkSGL864Kill 5 false = true := by
  decide
