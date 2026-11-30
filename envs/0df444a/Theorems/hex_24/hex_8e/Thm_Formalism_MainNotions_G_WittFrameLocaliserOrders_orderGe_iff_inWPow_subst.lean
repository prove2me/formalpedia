-- Prove2me | Theorems.hex_24.hex_8e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_orderGe_iff_inWPow_subst
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.orderGe_iff_inWPow_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:40:17.730231+00:00
-- url     : https://prove2.me/theorems/248e3541-673d-4d50-b2f6-9b1e6ee20bc1
-- title:
--   Witt Frame Localiser Orders: order Ge iff in WPow subst
-- statement:
--   The Witt Frame Localiser Orders construction uses the order Ge iff in WPow subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1562-L1564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1562-L1564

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.orderGe_iff_inWPow_subst {p n' r k : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [Algebra (WF p n') O] (w : O) (g' : Matrix (Fin k) (Fin k) (WF p n')) (F : MvPolynomial (TV n' k) (KK O)) (j : ℕ) :
    ordGe p n' O w n' r g' F j ↔ InWj w (subst p n' O w n' r g' F) j := by sorry
