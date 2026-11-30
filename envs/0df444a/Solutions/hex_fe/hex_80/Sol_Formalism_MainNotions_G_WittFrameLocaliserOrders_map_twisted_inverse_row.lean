-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.map_twisted_inverse_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:42:05.648147+00:00
-- url     : https://prove2.me/submissions/fa066a03-70c3-4e5a-99f6-5c75f0d19af7

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c2.hex_8d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_at_shift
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
theorem _root_.solution {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (a : ℤ) (b : Fin k) :
    MvPolynomial.map (algebraMap O (KK O))
      (∑ c : Fin k, X (posOf n' a, c) * C (algebraMap (WF p n') O (sigPow p n' a (g⁻¹ b c)))) =
      yg p n' O n' g a b := by
  unfold yg
  rw [map_sum, sigmaMatrix_inv_at_shift hg]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
  rfl
end Formalism.MainNotions.G.WittFrameLocaliserOrders
