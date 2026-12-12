-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.a_pi7_poly_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:04:08.487385+00:00
-- url     : https://prove2.me/submissions/49a5751c-0569-47f0-a7bf-247b521b0d60

import Mathlib.Tactic.NormNum

theorem solution :
    (18019 : Int) ^ 3 - 18019 ^ 2 * 10000 - 2 * 18019 * 10000 ^ 2 + 10000 ^ 3 < 0 := by
  norm_num
