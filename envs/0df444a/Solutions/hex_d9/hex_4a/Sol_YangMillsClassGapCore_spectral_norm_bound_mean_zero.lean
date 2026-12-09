-- Prove2me | solution 1 for YangMillsClassGapCore.spectral_norm_bound_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:33:15.922388+00:00
-- url     : https://prove2.me/submissions/824ddc72-4c2c-41bb-b168-1b17656c64a1

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
import Theorems.hex_43.hex_89.Thm_YangMillsClassGapCore_int_sq_nonneg
import Theorems.hex_2c.hex_25.Thm_YangMillsClassGapCore_sumFin_const_mul
import Theorems.hex_0b.hex_82.Thm_YangMillsClassGapCore_sumFin_le_sumFin

open YangMillsClassGapCore

theorem solution (n : Nat) (w f : Fin n → Int) (M : Int)
    (hM : ∀ i, w i ≤ M) :
    sumFin n (fun i => w i * (f i * f i)) ≤ M * sumFin n (fun i => f i * f i) := by
  rw [← sumFin_const_mul]
  apply sumFin_le_sumFin
  intro i
  exact Int.mul_le_mul_of_nonneg_right (hM i) (int_sq_nonneg (f i))
