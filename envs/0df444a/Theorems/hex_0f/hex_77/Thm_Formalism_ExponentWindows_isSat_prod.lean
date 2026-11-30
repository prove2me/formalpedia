-- Prove2me | Theorems.hex_0f.hex_77.Thm_Formalism_ExponentWindows_isSat_prod
-- name    : Formalism.ExponentWindows.isSat_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:32:17.63681+00:00
-- url     : https://prove2.me/theorems/0f770e8b-befc-45d8-9136-1804279dd1eb
-- title:
--   Exponent Windows: is Sat prod
-- statement:
--   The Exponent Windows construction uses the is Sat prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L36-L45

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

theorem Formalism.ExponentWindows.isSat_prod (ϖ : O) (S : Finset ℕ) (P : ℕ → PowerSeries O) (h : ∀ s ∈ S, IsSat ϖ (P s)) :
    IsSat ϖ (∏ s ∈ S, P s) := by sorry
