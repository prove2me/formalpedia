-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.sigmaMatrix_inv_at_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:46:44.930191+00:00
-- url     : https://prove2.me/submissions/76a977b2-9250-4a21-b5e6-079bd51f6eb5

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_30.hex_8d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigMat_eq_map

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
theorem _root_.solution {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (a : ℤ) :
    (sigMat p n' O g a)⁻¹ = sigMat p n' O g⁻¹ a := by
  rw [sigMat_eq_map, sigMat_eq_map]
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hg, Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
