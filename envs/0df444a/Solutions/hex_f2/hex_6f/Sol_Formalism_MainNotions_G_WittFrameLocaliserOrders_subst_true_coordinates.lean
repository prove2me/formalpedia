-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_true_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:11.567749+00:00
-- url     : https://prove2.me/submissions/06eac4e1-7869-42a6-ba49-c4bd55143b1e

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_40.hex_66.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_C_alt
import Theorems.hex_fe.hex_1f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_true_coordinates_eq_sum
import Theorems.hex_e1.hex_c7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_new_coordinate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
    (h : MvPolynomial (TV n' k) O) (hh : InTV r h) :
    subst p n' O w n' r g (hTrue p n' O n' g h) = MvPolynomial.map (algebraMap O (KK O)) h := by
  rw [true_coordinates_eq_sum, map_sum]
  conv_rhs => rw [(MvPolynomial.map (algebraMap O (KK O)) h).as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, subst_C_alt, map_prod, monomial_eq, coeff_map, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [map_pow, substitute_new_coordinate w r hg hn, newVar, if_neg]
  exact hh i (vars_map _ _ ((mem_vars i).2 ⟨d, hd, hi⟩))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
