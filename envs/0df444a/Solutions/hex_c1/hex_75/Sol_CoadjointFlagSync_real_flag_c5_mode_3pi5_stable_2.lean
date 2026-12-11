-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_c5_mode_3pi5_stable
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:32:19.826476+00:00
-- url     : https://prove2.me/submissions/ac006612-68bc-41a7-9411-9bcdc614a02d

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_19.hex_b1.Thm_CoadjointFlagSync_sq_nonneg

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 < 5 * (D * D) + 20 * (D * g) + 20 * (g * g)
      ∧ 0 < D * D
      ∧ 0 ≤ 5 * g * (D + g) * ((D + 2 * g) * (D + 2 * g)) := by
  have hDD : 0 < D * D := Int.mul_pos hD hD
  have hDg : 0 ≤ D * g := Int.mul_nonneg (Int.le_of_lt hD) hg
  have hgg : 0 ≤ g * g := sq_nonneg g
  have hdet1 : 0 ≤ 5 * g := by omega
  have hdet2 : 0 ≤ D + g := by omega
  have hdet3 : 0 ≤ (D + 2 * g) * (D + 2 * g) := sq_nonneg _
  refine ⟨by omega, hDD, Int.mul_nonneg (Int.mul_nonneg hdet1 hdet2) hdet3⟩
