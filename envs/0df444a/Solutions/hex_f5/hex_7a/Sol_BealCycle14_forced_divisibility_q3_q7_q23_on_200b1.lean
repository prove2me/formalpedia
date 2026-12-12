-- Prove2me | solution 1 for BealCycle14.forced_divisibility_q3_q7_q23_on_200b1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:47:37.158331+00:00
-- url     : https://prove2.me/submissions/6da8116f-5f02-4fdc-ab11-3b7118ed570d

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    ap200b1 3 = -2 ∧ ap200b1 7 = -2 ∧ ap200b1 23 = 2 ∧
    checkForcedDivisibilityQ 3 5 = true ∧
    checkForcedDivisibilityQ 7 5 = true ∧
    checkForcedDivisibilityQ 23 13 = true ∧
    4 * 3 = 12 ∧ 4 * 3 * 7 = 84 ∧ 4 * 3 * 7 * 23 = 1932 := by
  decide
