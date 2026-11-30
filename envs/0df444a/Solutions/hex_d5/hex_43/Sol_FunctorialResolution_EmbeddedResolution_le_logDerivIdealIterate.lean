-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.le_logDerivIdealIterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T11:49:15.763068+00:00
-- url     : https://prove2.me/submissions/c41fc413-f488-4310-86a8-c24eda816a92

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Theorems.hex_62.hex_2d.Thm_FunctorialResolution_EmbeddedResolution_le_logDerivIdeal
import Theorems.hex_01.hex_12.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealIterate_zero
import Theorems.hex_39.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealIterate_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ logDerivIdealIterate k P r J := by
  induction r with
  | zero => exact (logDerivIdealIterate_zero k P J).ge
  | succ r ih =>
      rw [logDerivIdealIterate_succ]
      exact ih.trans (le_logDerivIdeal k P _)
end FunctorialResolution.EmbeddedResolution
