-- Prove2me | solution 1 for F139HammingRookBoxSNF.rook_tau_n_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:34:54.851928+00:00
-- url     : https://prove2.me/submissions/3a9d58f9-9d68-45f0-a9dd-1f6c38c2a2b3

theorem solution (m n : Int) :
    (m - 2) + (n - m) = n - 2 := by
  omega
