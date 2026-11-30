-- Prove2me | Theorems.hex_1b.hex_41.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_row_power_mem_supported
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.row_power_mem_supported
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:41:13.701051+00:00
-- url     : https://prove2.me/theorems/1b410293-d3ee-4aaa-8339-3172ecc15c6f
-- title:
--   Witt Frame Localiser Orders: row power mem supported
-- statement:
--   The Witt Frame Localiser Orders construction uses the row power mem supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3301-L3304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3301-L3304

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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.row_power_mem_supported (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) (St : Set (TV n' k))
    (h : ∀ (l i : Fin r), (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) ∈ St) (l i : Fin r) :
    topPairingMatrix p O Fr hrk s l i ∈ supported O St := by sorry
