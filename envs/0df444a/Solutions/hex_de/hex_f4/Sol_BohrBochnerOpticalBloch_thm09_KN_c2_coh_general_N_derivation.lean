-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm09_KN_c2_coh_general_N_derivation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:05.677638+00:00
-- url     : https://prove2.me/submissions/737b137e-21f4-4c50-8819-21c45f83dc6e

import Mathlib

theorem solution (N : Int) :
    (N * (3 * N - 2) + N * (N * (N - 2)) = N * (N - 1) * (N + 2)) /\
    ((N * (N - 1) * (N + 2)) * (2 * N * N) * (4 * (N - 1) * (N + 1) * (N + 1)) =
     (8 * (N * N - 1) * (N * N - 1)) * (N * N * N * (N + 2))) := by
  constructor <;> ring
