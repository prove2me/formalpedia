-- Prove2me | solution 1 for GromovDistanceSNFCore.odd_cycle_interior_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:05:39.812461+00:00
-- url     : https://prove2.me/submissions/08ef582b-8c6e-41a5-90f8-87664302974d

theorem solution (k t : Nat) (htk : t <= k) :
    (k + 1 - t) + 2 * t + (k - t) = 2 * k + 1 := by
  omega
