-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm38_s5_global_denominators_31_100
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:32:49.531176+00:00
-- url     : https://prove2.me/submissions/80f1e391-538e-433b-806e-49692ccfb1e3

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (z y : Int)
    (hz0 : 0 ≤ z) (hz : 69 * z ≤ 31 * 6900)
    (hy0 : 0 ≤ y) (hy : 100 * y ≤ 31 * 6900) :
    1650 < 6900 - z - y ∧ 379500 < 690000 - 31 * (6900 + z) := by omega
