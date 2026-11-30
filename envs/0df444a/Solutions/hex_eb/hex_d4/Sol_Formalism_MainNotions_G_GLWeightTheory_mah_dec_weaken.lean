-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_dec_weaken
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:57:40.897254+00:00
-- url     : https://prove2.me/submissions/73ece03a-170c-4530-b265-7266d17b2759

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono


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
theorem _root_.solution {p : ℕ} {θ θ' s s' : ℝ} {f : ℕ → ℚ} (h : Dec p θ s f) (h1 : θ' ≤ θ) (h2 : s' ≤ s) :
    Dec p θ' s' f := by
  intro j
  refine padicGe_mono (h j) ?_
  have : θ' * (j : ℝ) ≤ θ * j := mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith
end Formalism.MainNotions.G.GLWeightTheory
