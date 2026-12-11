-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm07_KN_universal_slope_derivation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:38:34.697324+00:00
-- url     : https://prove2.me/submissions/9132f9ab-4fdb-4342-a6c3-fc692828da1f

theorem solution (N : Int) :
    (N + 2) + N * (N - 1) = N * N + 2 := by
  grind
