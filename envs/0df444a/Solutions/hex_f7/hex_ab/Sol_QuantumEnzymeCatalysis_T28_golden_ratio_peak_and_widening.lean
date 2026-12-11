-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T28_golden_ratio_peak_and_widening
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:59:23.117752+00:00
-- url     : https://prove2.me/submissions/6d4d4b8a-ab52-492a-b2df-31814e35182c

import Mathlib

theorem solution :
    ((1236 * 1236 + 2 * 1236 * 1000 - 4 * 1000000 : Int) < 0) ∧
    ((1237 * 1237 + 2 * 1237 * 1000 - 4 * 1000000 : Int) > 0) ∧
    (100000 * 100000 * 5 > 223606 * 223606) ∧ (3606 * 3 > 10000) := by norm_num
