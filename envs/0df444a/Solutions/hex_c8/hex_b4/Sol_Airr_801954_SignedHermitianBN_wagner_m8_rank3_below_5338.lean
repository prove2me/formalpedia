-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.wagner_m8_rank3_below_5338
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:06:32.711656+00:00
-- url     : https://prove2.me/submissions/f93c41d8-dfec-4118-b0b6-9d09ec1d91e5

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    let lhs : Int := 25 * 10000 ^ 2 - (16 * 5338 - 7 * 10000) ^ 2
    lhs ^ 2 < 512 * (10000 : Int) ^ 4 := by norm_num
