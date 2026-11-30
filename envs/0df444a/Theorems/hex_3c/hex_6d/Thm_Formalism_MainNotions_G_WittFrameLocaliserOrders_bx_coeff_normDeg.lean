-- Prove2me | Theorems.hex_3c.hex_6d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_coeff_normDeg
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_coeff_normDeg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:06.069125+00:00
-- url     : https://prove2.me/theorems/3c6db8a3-c573-59e4-9cd8-09cb3ad4c07a
-- title:
--   Witt Frame Localiser Orders: bx coeff norm Deg
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx coeff norm Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4021-L4032
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4021-L4032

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_coeff_normDeg (w : O) (r : ℕ) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g)
    {F : MvPolynomial (TV n' k) (KK O)} (hF : InA F) : bx_Gr w r (subst p n' O w n' r g F) := by sorry
