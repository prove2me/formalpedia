-- Prove2me | Theorems.hex_0d.hex_d8.Thm_P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
-- name    : P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:40.427341+00:00
-- url     : https://prove2.me/theorems/0dd84efa-acc5-4701-999d-e65f38c209fb
-- title:
--   P2 M Formalism Exponent Windows coprime Rat  pow pow 128430f34803: P2 M Formalism Exponent Windows coprime Rat  pow pow 128430f34803
-- statement:
--   The P2 M Formalism Exponent Windows coprime Rat  pow pow 128430f34803 construction uses the P2 M Formalism Exponent Windows coprime Rat  pow pow 128430f34803 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L80-L83

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]

theorem P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803 (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) (m n : ℕ) :
    CoprimeRat ϖ (P ^ m) (Q ^ n) := by sorry

alias «Formalism».«ExponentWindows».«coprimeRat₂_pow_pow» := P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
