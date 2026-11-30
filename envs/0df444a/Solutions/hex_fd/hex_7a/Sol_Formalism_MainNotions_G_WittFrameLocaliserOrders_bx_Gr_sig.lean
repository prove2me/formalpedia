-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:34.970128+00:00
-- url     : https://prove2.me/submissions/7ead5b87-7bdb-45f4-9f68-022731fec79a

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_33.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_C
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ) (a b : Fin k) :
    bx_Gr w r (C (sigMat p n' O g s a b) : MvPolynomial (TV n' k) (KK O)) :=
  bx_Gr_C (algebraMap (WF p n') O (sigPow p n' s (g a b)))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
