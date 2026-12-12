-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.srg_ladder_exact_fractions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:05:58.477057+00:00
-- url     : https://prove2.me/submissions/d0250b1b-4443-439c-a34a-0946f292330e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    16 * 15 = 30 * 8 ∧
    189 * 50 = 350 * 27 ∧
    45 * 16 = 80 * 9 ∧
    320 * 7 = 560 * 4 ∧
    756 * 44 = 1232 * 27 ∧
    1408 * 25 = 2200 * 16 := by norm_num
