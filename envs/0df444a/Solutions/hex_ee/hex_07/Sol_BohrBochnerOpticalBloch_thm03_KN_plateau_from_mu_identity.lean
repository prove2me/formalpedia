-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm03_KN_plateau_from_mu_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:37:44.46602+00:00
-- url     : https://prove2.me/submissions/bce97057-0037-4140-8f02-c21c2f27c1b6

theorem solution (N : Int) :
    (3 + (N * N - 1)) * (2 * N * N) = (2 + 2 * (N * N - 1)) * (N * N + 2) := by
  grind
