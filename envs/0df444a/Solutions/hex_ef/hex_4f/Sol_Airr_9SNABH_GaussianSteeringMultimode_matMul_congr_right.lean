-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:25:33.115987+00:00
-- url     : https://prove2.me/submissions/7e5d176f-448c-4fe7-ab10-8417bf5773d2

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_2e.hex_8b.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_congr
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m k n : Nat} (A : MatQ m k) {B C : MatQ k n} (h : B ≈ₘ C) :
    matMul A B ≈ₘ matMul A C :=
  fun _ j => finSum_congr (fun r => RatQ.mul_congr (RatQ.equiv_refl _) (h r j))
