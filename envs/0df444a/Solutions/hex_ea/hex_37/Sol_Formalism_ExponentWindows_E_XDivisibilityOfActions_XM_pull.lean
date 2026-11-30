-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.XM_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:33.858721+00:00
-- url     : https://prove2.me/submissions/d6dae282-e441-4873-834d-5f44e00ad621

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_24.hex_6c.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_span
import Theorems.hex_e2.hex_89.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_split
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (B : Base O) {ell j M g : ℕ} (hj : j ≤ ell) (hG : B.Good j M g) :
    ((⇑B.φ)^[ell] X) ^ M ∈ Ideal.span {B.ff' ell j M g} := by
  have := it_span B.φ (ell - j) hG.2.2
  rwa [it_pow, ← it_split B hj] at this
end Formalism.ExponentWindows.E.XDivisibilityOfActions
