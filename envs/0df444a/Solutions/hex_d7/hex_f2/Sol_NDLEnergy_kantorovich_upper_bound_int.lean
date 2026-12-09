-- Prove2me | solution 1 for NDLEnergy.kantorovich_upper_bound_int
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:51.296237+00:00
-- url     : https://prove2.me/submissions/eec46f5c-d3fa-4c4a-b60b-32f91288fe47

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (D M S R P Gap Dir E2 : Int)
    (hD : 0 ≤ D) (hGap : 0 ≤ Gap) (hDir : 0 ≤ Dir)
    (hE2 : E2 = (D + 1) * P - D * (S * S - R) - Gap)
    (hDirEq : Dir = 2 * (M * S - P)) :
    4 * D * E2 ≤ (D + 1) * (D + 1) * (M * M) + 4 * (D * D) * R := by
  have key : 4 * D * E2 =
      (D + 1) * (D + 1) * (M * M) + 4 * (D * D) * R
      - (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M)
      - 4 * D * Gap - 2 * D * (D + 1) * Dir := by
    subst hE2 hDirEq; grind
  have h1 : 0 ≤ (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M) := by
    rcases Int.le_total 0 (2 * D * S - (D + 1) * M) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h2 : 0 ≤ 4 * D * Gap := Int.mul_nonneg (Int.mul_nonneg (by decide) hD) hGap
  have h3 : 0 ≤ 2 * D * (D + 1) * Dir :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hD) (by omega)) hDir
  omega
