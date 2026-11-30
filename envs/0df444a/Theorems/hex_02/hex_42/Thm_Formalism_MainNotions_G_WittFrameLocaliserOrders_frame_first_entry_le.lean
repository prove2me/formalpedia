-- Prove2me | Theorems.hex_02.hex_42.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_first_entry_le
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_first_entry_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:46.328186+00:00
-- url     : https://prove2.me/theorems/024252b3-e220-5af8-af70-701cd79ee3a7
-- title:
--   Witt Frame Localiser Orders: frame first entry le
-- statement:
--   The Witt Frame Localiser Orders construction uses the frame first entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L959-L964
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L959-L964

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_first_entry_le (hV : Fr.Valid L₁ N₁) (j : ℤ) : ∀ i, i < r → Fr.fr j 0 ≤ Fr.fr j i := by sorry
