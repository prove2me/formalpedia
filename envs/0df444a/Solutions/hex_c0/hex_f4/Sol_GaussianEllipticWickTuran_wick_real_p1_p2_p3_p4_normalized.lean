-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p1_p2_p3_p4_normalized
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:01:06.725654+00:00
-- url     : https://prove2.me/submissions/f1aa4380-e234-4740-8a50-81adbc2631ee

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (1 + 2 : Int) = 3 ∧
    (3 + 24 + 8 : Int) = 35 ∧
    (5 + 90 + 120 + 16 : Int) = 231 ∧
    (35 + 1120 + 3360 + 1792 + 128 : Int) = 6435 := by decide
