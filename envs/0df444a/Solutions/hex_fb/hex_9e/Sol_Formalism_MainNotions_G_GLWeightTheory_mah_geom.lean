-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:20.650145+00:00
-- url     : https://prove2.me/submissions/b8711c59-4ffa-49ef-913a-da93c71adc1e

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (x : ℚ) (hx : 1 + x ≠ 0) (N : ℕ) :
    (1 + x)⁻¹ - 1 = ∑ i ∈ range (N + 1), (-x) ^ (i + 1) + (-x) ^ (N + 2) * (1 + x)⁻¹ := by
  have g := geom_sum_mul (-x) (N + 2)
  rw [sum_range_succ', pow_zero] at g
  have hI : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ hx
  linear_combination (1 + x)⁻¹ * g + (∑ i ∈ range (N + 1), (-x) ^ (i + 1) + 1) * hI
end Formalism.MainNotions.G.GLWeightTheory
