-- Prove2me | solution 1 for FrontierF134.kneser_perron_dist_eval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:23:45.009685+00:00
-- url     : https://prove2.me/submissions/1f8fccdd-670d-4117-9b48-c4b6c18e3e44

theorem solution (n N : Nat) (hN : 2 * N = n * (n - 1)) (hn : 2 ≤ n) :
    2 * (N + 2 * (n - 1) - 3) = n * (n - 1) + 4 * n - 10 := by omega
