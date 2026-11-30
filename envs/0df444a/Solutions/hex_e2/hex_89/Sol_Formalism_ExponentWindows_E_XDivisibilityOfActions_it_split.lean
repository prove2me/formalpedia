-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.it_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:24.634042+00:00
-- url     : https://prove2.me/submissions/eff61aab-4f68-4e4b-a4de-e4e45801c192

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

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
theorem _root_.solution (B : Base O) {ell j : ℕ} (h : j ≤ ell) (a : PowerSeries O) :
    (⇑B.φ)^[ell] a = (⇑B.φ)^[ell - j] ((⇑B.φ)^[j] a) := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
end Formalism.ExponentWindows.E.XDivisibilityOfActions
