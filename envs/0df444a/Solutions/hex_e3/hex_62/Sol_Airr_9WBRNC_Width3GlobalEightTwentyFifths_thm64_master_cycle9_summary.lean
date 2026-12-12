-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm64_master_cycle9_summary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:19.784347+00:00
-- url     : https://prove2.me/submissions/9d913040-f3cf-4441-8b82-53ae79a9299e

import Mathlib

theorem solution :
    (6 * 25 < 8 * 19) ∧
    (10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394)) ∧
    ((25 : Int) - 3 * 8 = 1) ∧
    (0 < 17 * 25 - 8 * 25 - 8 * 17) := by norm_num
