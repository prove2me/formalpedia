-- Prove2me | solution 1 for GromovDistanceSNFCore.odd_cycle_interior_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:05:28.443162+00:00
-- url     : https://prove2.me/submissions/f1885062-2737-4447-9884-5b7355d391b8

theorem solution (k t : Nat) (ht1 : 1 <= t) (htk : t <= k) :
    (t - 1) + 2 * (k + 1 - t) + t = 2 * k + 1 := by
  omega
