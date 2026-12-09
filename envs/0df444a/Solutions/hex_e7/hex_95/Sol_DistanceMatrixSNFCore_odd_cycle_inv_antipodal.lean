-- Prove2me | solution 1 for DistanceMatrixSNFCore.odd_cycle_inv_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:49:01.104726+00:00
-- url     : https://prove2.me/submissions/23f9322f-539a-44b9-b8ff-84b1ff254090

theorem solution (r : Nat) (hr : r ≥ 2) :
    (2 * r - 3) + 4 = 2 * r + 1 := by
  omega
