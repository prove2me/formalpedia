-- Prove2me | solution 1 for FrontierF131.universal_rank_plus_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:49:45.472811+00:00
-- url     : https://prove2.me/submissions/45668525-db64-46a5-97f0-1b7e05f19915

theorem solution (N rank_bound : Nat) (h : rank_bound ≤ N) :
    rank_bound + (N - rank_bound) = N := by
  omega
