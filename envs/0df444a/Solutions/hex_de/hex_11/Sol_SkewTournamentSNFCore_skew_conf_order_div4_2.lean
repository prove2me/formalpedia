-- Prove2me | solution 2 for SkewTournamentSNFCore.skew_conf_order_div4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:09:11.590486+00:00
-- url     : https://prove2.me/submissions/e5ee9c8c-cf4a-474c-abe7-e32f103c6865

theorem solution (k : Nat) : (4 * k + 3 + 1) % 4 = 0 := by omega
