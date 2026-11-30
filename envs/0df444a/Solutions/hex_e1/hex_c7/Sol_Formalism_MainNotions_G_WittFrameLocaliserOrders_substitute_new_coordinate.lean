-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_new_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:12:04.247111+00:00
-- url     : https://prove2.me/submissions/d64c44e6-1433-45a4-badd-2d819fa27def

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_18.hex_c7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_xg
import Theorems.hex_28.hex_5f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_yg
import Theorems.hex_4e.hex_a9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_natCast_self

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
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hn : Even n')
    (v : TV n' k) : subst p n' O w n' r g (newCoord p n' O n' g v) = newVar w r v := by
  unfold newCoord
  split_ifs with h
  · rw [subst_xg w r hg hn _ ((Int.even_coe_nat _).2 h), posOf_natCast_self]
  · rw [subst_yg w r hg hn _ (fun h' => h ((Int.even_coe_nat _).1 h')), posOf_natCast_self]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
