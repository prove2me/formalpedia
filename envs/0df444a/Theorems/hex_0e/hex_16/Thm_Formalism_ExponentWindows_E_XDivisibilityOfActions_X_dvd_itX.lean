-- Prove2me | Theorems.hex_0e.hex_16.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_X_dvd_itX
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.X_dvd_itX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:43.569816+00:00
-- url     : https://prove2.me/theorems/0e16a64d-a520-5889-b9a5-717c738f8394
-- title:
--   XDivisibility Of Actions: X dvd it X
-- statement:
--   The XDivisibility Of Actions construction uses the X dvd it X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L40-L45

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.X_dvd_itX (B : Base O) (h : B.E3) (k : ℕ) : X ∣ (⇑B.φ)^[k] X := by sorry
