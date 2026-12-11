-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm09_KN_c2_coh_general_N_derivation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:39:02.666715+00:00
-- url     : https://prove2.me/submissions/5293dd38-e3ec-43b3-a99c-008e7070465f

theorem solution (N : Int) :
    (N * (3 * N - 2) + N * (N * (N - 2)) = N * (N - 1) * (N + 2)) /\
    ((N * (N - 1) * (N + 2)) * (2 * N * N) * (4 * (N - 1) * (N + 1) * (N + 1)) =
     (8 * (N * N - 1) * (N * N - 1)) * (N * N * N * (N + 2))) := by
  constructor <;> grind
