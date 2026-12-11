-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm23_K2_at_gamma1_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:40:55.307515+00:00
-- url     : https://prove2.me/submissions/c06b3218-f9bb-43d0-b4d1-7249ac0e4349

import Mathlib
theorem solution (h k : Int) :
    let P_at_1 := 8 * h * h + 8 * k - 8 - 16 * h * h * k - 4 * h * h - 24 * k * k +
                  36 * k - 12 + 32 * h * h * k - 16 * h * h + 16 * k * k * k -
                  32 * k * k + 24 * k - 6 - 16 * h * h * k + 12 * h * h -
                  4 * k * k + 4 * k - 1
    P_at_1 = (4 * k - 3) * (2 * k - 3) * (2 * k - 3) := by
  intro P; simp only [P]; ring
