-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k5_uniqueness_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:35:41.184606+00:00
-- url     : https://prove2.me/submissions/4166f1cb-faa2-44db-804a-da52d5e2ad1d

theorem solution (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hfin : 22 * (78 * r - 46 * r2) ≤ 22 * 16 + 156) : False := by
  omega
