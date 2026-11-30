-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.true_coordinates_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:51:38.892308+00:00
-- url     : https://prove2.me/submissions/61fbb940-0927-4b55-8c64-fb0adc6ad556

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (g : Matrix (Fin k) (Fin k) (WF p n')) (h : MvPolynomial (TV n' k) O) :
    hTrue p n' O n' g h = ∑ d ∈ (MvPolynomial.map (algebraMap O (KK O)) h).support,
      C (algebraMap O (KK O) (h.coeff d)) * ∏ i ∈ d.support, (newCoord p n' O n' g i) ^ d i := by
  unfold hTrue
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map]; rfl
end Formalism.MainNotions.G.WittFrameLocaliserOrders
