-- Prove2me | solution 1 for SimplicialBrouwer.cert_thresholds_and_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:44:20.310208+00:00
-- url     : https://prove2.me/submissions/fe4266a4-ca40-4869-bd52-2ba926e0bcd1

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution :
    -- r = 2: k_*(2) = 13; g_2(y_peak) = C(13,2) + 3*13 = 117; 4*g_1(y_*) = 3*(2*sqrt(39))^2 = 468 = 4*117
    (1 + 2 * 2 * 3 / (1 * 1) = 13) ∧
    (13 * 12 / 2 + 3 * 13 = 117) ∧
    (3 * (4 * 39) = 4 * 117) ∧
    -- r = 3: k_*(3) = 7; g_2(y_peak) = C(7,2) + 3*7 = 42; 3*g_1(y_*) = 2*(3*sqrt(7))^2 = 126 = 3*42
    (1 + 2 * 3 * 4 / (2 * 2) = 7) ∧
    (7 * 6 / 2 + 3 * 7 = 42) ∧
    (2 * (9 * 7) = 3 * 42) ∧
    -- r = 4: 1 + 2*4*5/9 = 49/9 lies strictly between 5 and 6 (45 < 49 < 54)
    (9 * 5 < 9 + 2 * 4 * 5 ∧ 9 + 2 * 4 * 5 < 9 * 6) ∧
    -- Asymptotic leading constant corridor at r = 2: 1/4 < 3/8 (2 < 3)
    (2 * 1 < 3) := by
  decide
