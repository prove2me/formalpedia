-- Prove2me | solution 2 for RechtReComplete45.counterexample_5_5_exact_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:29:04.954294+00:00
-- url     : https://prove2.me/submissions/ed3a5816-78bb-464b-8072-202903ffa41f

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    f55Num 7 25 * 390625 = (-470844) * f55Den 25 := by decide
