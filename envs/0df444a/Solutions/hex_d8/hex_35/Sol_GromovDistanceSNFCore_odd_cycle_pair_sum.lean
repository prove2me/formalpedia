-- Prove2me | solution 1 for GromovDistanceSNFCore.odd_cycle_pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:06:07.928666+00:00
-- url     : https://prove2.me/submissions/b6a38fe2-3842-47f7-969c-f8537c6745d9

theorem solution (k t : Nat) (htk : t <= k) :
    (k + 1 - t) + t = k + 1 := by
  omega
