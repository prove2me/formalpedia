-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.strict_rank_staircase_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:05:41.223596+00:00
-- url     : https://prove2.me/submissions/0c900631-69cc-4874-8735-347ef0d88c6b

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    1 * 10000 < 2 * 5236 ∧
    5236 < 5245 ∧
    5245 < 5337 ∧
    5337 * 16 < 10000 * 9 ∧
    9 * 7 < 16 * 4 ∧
    4 * 44 < 7 * 27 ∧
    27 * 25 < 44 * 16 := by norm_num
