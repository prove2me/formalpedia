-- Prove2me | Theorems.hex_02.hex_72.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025
-- name    : P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:39.064831+00:00
-- url     : https://prove2.me/theorems/027202c0-346d-5337-9e7a-e5c6ffbe95f1
-- title:
--   P2 M Formalism Exponent Windows E XDivisibility Of Actions  p 16fd97e2d025: P2 M Formalism Exponent Windows E XDivisibility Of Actions  p 16fd97e2d025
-- statement:
--   The P2 M Formalism Exponent Windows E XDivisibility Of Actions  p 16fd97e2d025 construction uses the P2 M Formalism Exponent Windows E XDivisibility Of Actions  p 16fd97e2d025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L47-L61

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

theorem P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025 (B : Base O) (h3 : B.E3) (h4 : B.E4) (s : ℕ) :
    ∃ a : PowerSeries O, B.γ (B.p s) = B.p s * (1 + X * a) := by sorry

alias «Formalism».«ExponentWindows».«E».«XDivisibilityOfActions».«γp» := P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions__p_16fd97e2d025
