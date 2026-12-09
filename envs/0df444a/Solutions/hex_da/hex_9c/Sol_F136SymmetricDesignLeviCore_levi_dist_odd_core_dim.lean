-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_dist_odd_core_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:16:26.610513+00:00
-- url     : https://prove2.me/submissions/1b18af9b-cea8-4dd2-b031-ccc862e67837

theorem solution (v : Nat) (hv : 3 <= v) :
    (v - 1) + (v - 2) + 3 = 2 * v := by omega
