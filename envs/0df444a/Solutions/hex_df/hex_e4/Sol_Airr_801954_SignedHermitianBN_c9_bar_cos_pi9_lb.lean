-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.c9_bar_cos_pi9_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:08:00.241525+00:00
-- url     : https://prove2.me/submissions/c2c9a748-eec0-466b-9e06-06b14aef947b

theorem solution :
    8 * (9396 : Int) ^ 3 - 6 * 9396 * 10000 ^ 2 - 10000 ^ 3 < 0 := by decide
