-- Prove2me | solution 1 for TaylorTwoGraphSNFCore.t04_dist_partition_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T10:18:51.49375+00:00
-- url     : https://prove2.me/submissions/e756aece-f7d0-46d4-967c-4cf2f92eacfa

theorem solution (q : Nat) (hq_odd : q % 2 = 1) :
    (q + 3) / 2 + (q - 1) / 2 + 1 + q = 2 * (q + 1) := by omega
