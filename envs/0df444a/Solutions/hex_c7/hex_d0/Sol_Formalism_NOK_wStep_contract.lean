-- Prove2me | solution 1 for Formalism.NOK.wStep_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:55.896361+00:00
-- url     : https://prove2.me/submissions/99b7eae5-ccf3-41fb-b33c-75c9f08e7867

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution {ℓ H lam z t : ℝ} (hℓ : 3 ≤ ℓ) (hlam : 0 ≤ lam) (hz : 0 ≤ z)
    (hH : H + lam = (ℓ - 1) * t) :
    WStep ℓ H lam ((ℓ - 1) * z + t + 2) ≤ z + t + 2 := by
  have hd : 0 < ℓ - 1 := by linarith
  have hD : 0 < ℓ ^ 2 - ℓ + 1 := by nlinarith
  have e1 : H / (ℓ - 1) ≤ z + t + 1 := by
    rw [div_le_iff₀ hd]; nlinarith
  have e2 : (ℓ * ((ℓ - 1) * z + t + 2) + (ℓ - 1) * (H + lam)) / (ℓ ^ 2 - ℓ + 1) ≤ z + t + 1 := by
    rw [div_le_iff₀ hD, hH]; nlinarith
  unfold WStep
  have := max_le e1 e2
  linarith
end Formalism.NOK
