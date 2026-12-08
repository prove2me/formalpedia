-- Prove2me | solution 1 for LineGraphCore.line_f2_rank_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:39:05.466351+00:00
-- url     : https://prove2.me/submissions/4dc33954-62f3-45c1-87d8-b6d6c49699ba

theorem solution (k : Nat) :
    2 * ((2 * k + 1 - 1) / 2) = 2 * k := by
  omega
