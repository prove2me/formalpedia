-- Prove2me | Theorems.hex_46.hex_78.Thm_Formalism_ExponentWindows_finrank_saturation_le
-- name    : Formalism.ExponentWindows.finrank_saturation_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:40:57.060459+00:00
-- url     : https://prove2.me/theorems/4678a285-b2db-5053-9144-17fac172668b
-- title:
--   Exponent Windows: finrank saturation le
-- statement:
--   The Exponent Windows construction uses the finrank saturation le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L91-L109

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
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
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}

theorem Formalism.ExponentWindows.finrank_saturation_le (hϖ : Irreducible ϖ) (T : Submodule O (Fin r → O)) :
    finrank O (saturation ϖ T) ≤ finrank O T := by sorry
