-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:23:33.674318+00:00
-- url     : https://prove2.me/submissions/afe9ef43-1b6a-41dd-8e1b-3876322496e5

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_66.hex_60.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_mul
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_71.hex_66.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_zero_mul

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (n : Nat) (f : Fin n → RatQ) (c : RatQ),
    finSum n (fun i => f i * c) ≈ finSum n f * c
  | 0, _, c => RatQ.equiv_symm (RatQ.zero_mul c)
  | n + 1, f, c => by
      simp only [finSum]
      exact RatQ.equiv_trans
        (RatQ.add_congr (solution n (fun i => f i.castSucc) c) (RatQ.equiv_refl _))
        (RatQ.equiv_symm (RatQ.add_mul _ _ c))
