-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.sub_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:18:45.664528+00:00
-- url     : https://prove2.me/submissions/7e4d1152-4b64-4c4e-9733-9cc6b6b849ed

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_a2.hex_53.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_neg_congr

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {a b c d : RatQ} (h1 : a ≈ b) (h2 : c ≈ d) : a - c ≈ b - d :=
  add_congr h1 (neg_congr h2)
