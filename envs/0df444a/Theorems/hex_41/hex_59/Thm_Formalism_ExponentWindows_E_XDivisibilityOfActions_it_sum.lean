-- Prove2me | Theorems.hex_41.hex_59.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_it_sum
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.it_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:24.42557+00:00
-- url     : https://prove2.me/theorems/41590673-c352-5b4c-a39c-825663e9ea79
-- title:
--   XDivisibility Of Actions: it sum
-- statement:
--   The XDivisibility Of Actions construction uses the it sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L274-L276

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.it_sum (f : PowerSeries O →ₐ[O] PowerSeries O) (k : ℕ) {ι : Type} (s : Finset ι)
    (g : ι → PowerSeries O) : (⇑f)^[k] (∑ t ∈ s, g t) = ∑ t ∈ s, (⇑f)^[k] (g t) := by sorry
