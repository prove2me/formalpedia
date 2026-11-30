-- Prove2me | Theorems.hex_1f.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frobenius_twisted_matrix_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.frobenius_twisted_matrix_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:12.512126+00:00
-- url     : https://prove2.me/theorems/1f84d7f6-89ba-5aff-bce4-ef23f46f6cf6
-- title:
--   Witt Frame Localiser Orders: frobenius twisted matrix mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the frobenius twisted matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3589-L3591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3589-L3591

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.frobenius_twisted_matrix_mul (A B : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) :
    sigMat p n' O (A * B) a = sigMat p n' O A a * sigMat p n' O B a := by sorry
