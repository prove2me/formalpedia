-- Prove2me | Theorems.hex_2c.hex_65.Thm_P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd
-- name    : P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:37.545237+00:00
-- url     : https://prove2.me/theorems/2c650898-5d26-5b8a-ab78-c70fa14bc0ec
-- title:
--   P2 M Formalism Exponent Windows E XDivisibility Of Actions   pow one 7e21a9e3cacd: P2 M Formalism Exponent Windows E XDivisibility Of Actions   pow one 7e21a9e3cacd
-- statement:
--   The P2 M Formalism Exponent Windows E XDivisibility Of Actions   pow one 7e21a9e3cacd construction uses the P2 M Formalism Exponent Windows E XDivisibility Of Actions   pow one 7e21a9e3cacd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L63-L71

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

theorem P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd {B : Base O} {x : PowerSeries O}
    (h : ∃ a : PowerSeries O, B.γ x = x * (1 + X * a)) (k : ℕ) :
    ∃ a : PowerSeries O, B.γ (x ^ k) = x ^ k * (1 + X * a) := by sorry

alias «Formalism».«ExponentWindows».«E».«XDivisibilityOfActions».«γ_pow_one» := P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd
