-- Prove2me | Theorems.hex_21.hex_72.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_entry_integral
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_entry_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:10:31.561742+00:00
-- url     : https://prove2.me/theorems/2172354b-4898-4acb-8d18-1f1089747060
-- title:
--   Witt Frame Localiser Orders: sigma Matrix entry integral
-- statement:
--   The Witt Frame Localiser Orders construction uses the sigma Matrix entry integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1436-L1440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1436-L1440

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_entry_integral {f : ℕ} [Algebra (WF p f) O] {k : ℕ} (w : O) {σ : Type} (g : Matrix (Fin k) (Fin k) (WF p f))
    (s : ℤ) (a b : Fin k) : InWj w (C (sigMat p f O g s a b) : MvPolynomial σ (KK O)) 0 := by sorry
