-- Prove2me | solution 1 for DistanceMatrixSNFCore.even_cycle_antipodal_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:47:09.812367+00:00
-- url     : https://prove2.me/submissions/9651d4c3-9969-4fd7-ade7-d714c907fea0

theorem solution (s j : Nat) (hj : j ≤ s) :
    j + (s - j) = s := by
  omega
