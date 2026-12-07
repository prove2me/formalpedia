-- Prove2me | solution 2 for Eden.volumeDefect_integrand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:58.984866+00:00
-- url     : https://prove2.me/submissions/6d39749c-d56c-4237-9c36-68945347e039

import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_62.hex_d6.Def_Eden_Uniqueness
import Definitions.hex_98.hex_10.Def_Eden_VolumeConsequences
set_option autoImplicit true
noncomputable section
open Eden
theorem solution (c τ : ℝ) (p : PhaseSpace) :
    0 ≤ (radiusSq₁ (evolution c τ p) - 1) ^ 2 +
      (radiusSq₂ (evolution c τ p) - 1) ^ 2 := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
