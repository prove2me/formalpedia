-- Prove2me | solution 1 for DistanceLaplacianSNFCore.paley_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:55:09.216167+00:00
-- url     : https://prove2.me/submissions/ee97cead-3cd6-4bcc-9ce0-19bc27d15a80

theorem solution (t : Nat) (ht : 1 <= t) :
    2 * t + 1 + (2 * t - 1) + 1 = 4 * t + 1 := by
  omega
