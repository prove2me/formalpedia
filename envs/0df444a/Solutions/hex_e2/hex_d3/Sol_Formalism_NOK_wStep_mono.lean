-- Prove2me | solution 1 for Formalism.NOK.wStep_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:19:39.545314+00:00
-- url     : https://prove2.me/submissions/05d8545d-c555-4214-981c-37bc5cc4e7cf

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
theorem _root_.solution {ℓ H H' lam a a' : ℝ} (hℓ : 3 ≤ ℓ) (hH : H ≤ H') (ha : a ≤ a') :
    WStep ℓ H lam a ≤ WStep ℓ H' lam a' := by
  have hd : 0 < ℓ - 1 := by linarith
  have hD : 0 < ℓ ^ 2 - ℓ + 1 := by nlinarith
  unfold WStep
  have h1 : H / (ℓ - 1) ≤ H' / (ℓ - 1) := div_le_div_of_nonneg_right hH hd.le
  have h2 : (ℓ * a + (ℓ - 1) * (H + lam)) / (ℓ ^ 2 - ℓ + 1) ≤
      (ℓ * a' + (ℓ - 1) * (H' + lam)) / (ℓ ^ 2 - ℓ + 1) := by
    apply div_le_div_of_nonneg_right _ hD.le
    have : ℓ * a ≤ ℓ * a' := mul_le_mul_of_nonneg_left ha (by linarith)
    have : (ℓ - 1) * (H + lam) ≤ (ℓ - 1) * (H' + lam) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    linarith
  have := max_le_max h1 h2
  linarith
end Formalism.NOK
