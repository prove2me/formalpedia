-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_complex_p1_p2_p3_p4_normalized
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:01:23.352042+00:00
-- url     : https://prove2.me/submissions/df1ab3dc-12e6-4430-a162-759967db20c9

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (1 + 1 : Int) = 2 ∧
    (1 + 4 + 1 : Int) = 6 ∧
    (1 + 9 + 9 + 1 : Int) = 20 ∧
    (1 + 16 + 36 + 16 + 1 : Int) = 70 := by decide
