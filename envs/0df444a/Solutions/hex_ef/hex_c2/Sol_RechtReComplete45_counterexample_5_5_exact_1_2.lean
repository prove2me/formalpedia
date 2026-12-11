-- Prove2me | solution 2 for RechtReComplete45.counterexample_5_5_exact_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:28:42.252528+00:00
-- url     : https://prove2.me/submissions/6409fd27-cf4c-4e9c-9608-b1a74140c487

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    f55Num 23 80 * 80000 = (-96387) * f55Den 80 := by decide
