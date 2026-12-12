-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm64_master_cycle9_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:24:49.538812+00:00
-- url     : https://prove2.me/submissions/8025ae39-8b86-4efc-87c3-34eeafca0dc3

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    (6 * 25 < 8 * 19) ∧
    (10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394)) ∧
    ((25 : Int) - 3 * 8 = 1) ∧
    (0 < 17 * 25 - 8 * 25 - 8 * 17) := by
  omega
