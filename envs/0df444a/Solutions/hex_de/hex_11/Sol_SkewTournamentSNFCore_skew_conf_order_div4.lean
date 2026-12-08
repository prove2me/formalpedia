-- Prove2me | solution 1 for SkewTournamentSNFCore.skew_conf_order_div4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:24.20551+00:00
-- url     : https://prove2.me/submissions/31c21984-076f-45d0-b19c-2f60b65ad992


theorem solution (k : Nat) : (4 * k + 3 + 1) % 4 = 0 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
