-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_odd_row_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:49.277954+00:00
-- url     : https://prove2.me/submissions/e3410889-bb87-480e-ae9f-14c3a6f618ab

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_28.hex_5f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_yg
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_odd_index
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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hn : Even n') (a : ℤ)
    (ha : ¬ Even a) (c : Fin k) (hc : c.val < r) : subst p n' O w n' r g (yg p n' O n' g a c) =
      C (algebraMap O (KK O) w) * X (posOf n' a, c) := by
  rw [subst_yg w r hg hn a ha]
  unfold newVar
  rw [if_pos ((normal_variable_iff_odd_index (fun h => ha ((posOf_even hn a).1 h)) _).mpr hc)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
