-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.it_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:47:09.27595+00:00
-- url     : https://prove2.me/submissions/bb69d16b-03e1-4dd3-a395-fe3890c58914

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_dc.hex_4d.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_C
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow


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
theorem _root_.solution (B : Base O) (k K : ℕ) : (⇑B.φ)^[k] (B.lc ^ K) = B.lc ^ K := by
  rw [lc_pow, it_C]
end Formalism.ExponentWindows.E.XDivisibilityOfActions
