-- Prove2me | Theorems.hex_40.hex_2d.Thm_Formalism_ExponentWindows_finrank_iInf_ge
-- name    : Formalism.ExponentWindows.finrank_iInf_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:41:23.254994+00:00
-- url     : https://prove2.me/theorems/402d137c-61ec-4680-baff-afaa93f590db
-- title:
--   Exponent Windows: finrank i Inf ge
-- statement:
--   The Exponent Windows construction uses the finrank i Inf ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L120-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean#L120-L141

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

theorem Formalism.ExponentWindows.finrank_iInf_ge (m : ℕ) (C : ℕ → Submodule O (Fin r → O)) (Up : Finset ℕ)
    (hC : ∀ s ∈ Up, r ≤ finrank O (C s) + m) :
    r ≤ finrank O ↥(⨅ s ∈ Up, C s) + m * Up.card := by sorry
