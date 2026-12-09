-- Prove2me | solution 1 for DistanceMatrixSNFCore.even_cycle_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:46:53.180893+00:00
-- url     : https://prove2.me/submissions/59ca27ab-0c02-4a46-b604-301ee1ff1e69

theorem solution (s : Nat) (hs : s ≥ 1) :
    2 * s = (s + 1) + (s - 1) := by
  omega
