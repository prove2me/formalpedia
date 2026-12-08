-- Prove2me | solution 3 for Eden.volumeDefect_integrand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:03.016489+00:00
-- url     : https://prove2.me/submissions/9f2d9cc3-3c5f-488d-b4bb-854f95889133

import Definitions.hex_d2.hex_97.Def_Eden_VolumeGrowth
import Definitions.hex_62.hex_d6.Def_Eden_Uniqueness
import Definitions.hex_98.hex_10.Def_Eden_VolumeConsequences
set_option autoImplicit true
noncomputable section
open Eden
theorem solution (c τ : ℝ) (p : PhaseSpace) :
    0 ≤ (radiusSq₁ (evolution c τ p) - 1) ^ 2 +
      (radiusSq₂ (evolution c τ p) - 1) ^ 2 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold evolution; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
