-- Prove2me | Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_zero_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:30:58.692723+00:00
-- url     : https://prove2.me/theorems/09f02b92-47b1-4176-8035-0066c95f6604
-- title:
--   Witt Frame Localiser Orders: in WPow zero mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the in WPow zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L96-L97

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_zero_mul {P Q : MvPolynomial σ (KK O)} (hP : InWj w P 0) (hQ : InWj w Q 0) : InWj w (P * Q) 0 := by sorry
