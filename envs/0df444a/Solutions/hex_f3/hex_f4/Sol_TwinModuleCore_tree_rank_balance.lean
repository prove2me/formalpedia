-- Prove2me | solution 1 for TwinModuleCore.tree_rank_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:22:10.809189+00:00
-- url     : https://prove2.me/submissions/8385da0d-25fd-4616-9290-1e5a874411c5

theorem solution (k : Nat) (hk : 2 ≤ k) :
    (k - 1) + 1 = k := by
  omega
