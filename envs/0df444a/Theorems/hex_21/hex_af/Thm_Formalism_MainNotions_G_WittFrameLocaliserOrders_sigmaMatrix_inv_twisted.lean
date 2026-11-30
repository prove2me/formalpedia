-- Prove2me | Theorems.hex_21.hex_af.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_twisted
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_twisted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:53.346224+00:00
-- url     : https://prove2.me/theorems/21af4afb-4f3d-5d04-8654-72544b7a4830
-- title:
--   Witt Frame Localiser Orders: sigma Matrix inv twisted
-- statement:
--   The Witt Frame Localiser Orders construction uses the sigma Matrix inv twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L477-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L477-L481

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_twisted {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg' : IsGLW g') (s : ℤ) :
    (sigMat p n' O g' s)⁻¹ = sigMat p n' O g'⁻¹ s := by sorry
