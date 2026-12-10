-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:22:21.096663+00:00
-- url     : https://prove2.me/submissions/0d885e57-1491-4f13-8201-7156ba8b192a

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ {n : Nat} {f g : Fin n → RatQ},
    (∀ i, f i ≈ g i) → finSum n f ≈ finSum n g
  | 0, _, _, _ => RatQ.equiv_refl _
  | n + 1, _, _, h => RatQ.add_congr (solution (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)
