-- Prove2me | Theorems.hex_1a.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_next
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_next
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:54.515789+00:00
-- url     : https://prove2.me/theorems/1a635044-15e6-59b4-b7a9-eac5f8bedf79
-- title:
--   Witt Frame Localiser Orders: bf next
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2819-L2841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2819-L2841

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_next {M : ℕ} (hcond : ∀ s₀ < t, ∃ j ≤ M, Formalism.G0.Marked T r u ((s₀ + j) % t)) (hMt : M + 1 < t) {a : ℕ}
    (ha : a < (bf_MS T r u t).card) :
    (a + 1 < (bf_MS T r u t).card → bf_ms T r u t (a + 1) ≤ bf_ms T r u t a + M + 1) ∧
    (a + 1 = (bf_MS T r u t).card → bf_ms T r u t 0 + t ≤ bf_ms T r u t a + M + 1) := by sorry
