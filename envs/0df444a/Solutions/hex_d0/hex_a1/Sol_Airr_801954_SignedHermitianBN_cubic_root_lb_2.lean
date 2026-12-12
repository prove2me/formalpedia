-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.cubic_root_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:10:43.286194+00:00
-- url     : https://prove2.me/submissions/5cdb560d-6945-4663-ad21-007f673813b2

theorem solution :
    100 * (524479 : Int) ^ 3 - 36 * 524479 ^ 2 * 1000000 -
      524479 * 1000000 ^ 2 - 4 * 1000000 ^ 3 < 0 := by decide
