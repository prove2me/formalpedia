-- Prove2me | solution 2 for NDLEnergy.kantorovich_upper_bound_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:03:44.672248+00:00
-- url     : https://prove2.me/submissions/545e8db4-40f5-48bf-8263-f5035fd2ba70

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_a8.hex_a2.Thm_NDLEnergy_kantorovich_four_term_master_identity
import Theorems.hex_8a.hex_44.Thm_NDLEnergy_sq_nonneg_int

open NDLEnergy

theorem solution (D M S R P Gap Dir E2 : Int)
    (hD : 0 ≤ D) (hGap : 0 ≤ Gap) (hDir : 0 ≤ Dir)
    (hE2 : E2 = (D + 1) * P - D * (S * S - R) - Gap)
    (hDirEq : Dir = 2 * (M * S - P)) :
    4 * D * E2 ≤ (D + 1) * (D + 1) * (M * M) + 4 * (D * D) * R := by
  have hid := kantorovich_four_term_master_identity D M S R P Gap Dir E2 hE2 hDirEq
  have h1 : 0 ≤ (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M) := sq_nonneg_int _
  have h2 : 0 ≤ 4 * D * Gap := Int.mul_nonneg (Int.mul_nonneg (by decide) hD) hGap
  have hD1 : 0 ≤ D + 1 := by omega
  have h3 : 0 ≤ 2 * D * (D + 1) * Dir :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hD) hD1) hDir
  omega
