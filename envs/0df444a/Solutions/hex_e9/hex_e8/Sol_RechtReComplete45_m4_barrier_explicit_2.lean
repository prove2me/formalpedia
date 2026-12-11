-- Prove2me | solution 2 for RechtReComplete45.m4_barrier_explicit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:31:02.464003+00:00
-- url     : https://prove2.me/submissions/699d923a-37b3-491e-b488-4b5ddb82f563

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    fact 4 = 24 ∧ fact 4 > 0 ∧ -fact 4 < 0 := by decide
