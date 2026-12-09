-- Prove2me | solution 1 for HammingJohnsonCore.low_rank_decoupling_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:27:25.682864+00:00
-- url     : https://prove2.me/submissions/0b2e9a3b-af27-4763-b2fc-fb76ebf33a29

theorem solution (N r : Nat) (h : 2 * r ≤ N) :
    r + (N - 2 * r) + r = N := by
  omega
