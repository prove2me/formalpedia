-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_c5_mode_pi_stable
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:32:36.434836+00:00
-- url     : https://prove2.me/submissions/d210c3e8-5c07-4f6c-9766-cefd968a394a

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_19.hex_b1.Thm_CoadjointFlagSync_sq_nonneg

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 < 5 * (D * D) + 20 * (D * g + g * g)
      ∧ 0 < 3 * (D * D) + 4 * (D * g + g * g)
      ∧ 0 ≤ 5 * g * (D + g) * (D * D + 12 * (D * g + g * g))
      ∧ 0 ≤ 5 * g * (D + g) * (D * D + 4 * (D * g + g * g)) := by
  have hDD : 0 < D * D := Int.mul_pos hD hD
  have hDg : 0 ≤ D * g := Int.mul_nonneg (Int.le_of_lt hD) hg
  have hgg : 0 ≤ g * g := sq_nonneg g
  have h5g : 0 ≤ 5 * g := by omega
  have hDp : 0 ≤ D + g := by omega
  have hpre : 0 ≤ 5 * g * (D + g) := Int.mul_nonneg h5g hDp
  refine ⟨by omega, by omega,
          Int.mul_nonneg hpre (by omega),
          Int.mul_nonneg hpre (by omega)⟩
