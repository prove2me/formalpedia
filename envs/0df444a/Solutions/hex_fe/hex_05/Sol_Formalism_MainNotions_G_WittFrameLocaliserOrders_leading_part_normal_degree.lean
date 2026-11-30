-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.leading_part_normal_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:32:23.777405+00:00
-- url     : https://prove2.me/submissions/19190994-556d-4329-881b-d33a49267011

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_normal_degree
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
variable {n' k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (r o : ℕ) (a : KK O) (P : MvPolynomial (TV n' k) O)
    (hP : IsWeightedHomogeneous (normalVariableWeight n' k r) P o) :
    ∀ m ∈ (C a * MvPolynomial.map (algebraMap O (KK O)) P).support, normDeg r m = o := by
  intro m hm
  rw [← weight_eq_normal_degree]
  apply hP
  intro h0
  apply mem_support_iff.mp hm
  rw [coeff_C_mul, coeff_map, h0, map_zero, mul_zero]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
