-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.k3_leading_support_normDeg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:39:20.726484+00:00
-- url     : https://prove2.me/submissions/fea35101-faa2-4531-ba15-d839d0bd7a8d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_a3.hex_a5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_homog_zero_of_inT
import Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_leading_part_normal_degree
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_odd_index
import Theorems.hex_9d.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pairing_matrix_supported_tops
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (hn : Even n') (s : ℤ) (hs : ¬ Even s)
    (hA : RowsEvenTopsBefore Fr s) (l : Fin r) :
    ∀ m ∈ (pairingKeyLeadingPart p w Fr hrk s l).support, normDeg r m = 1 := by
  refine leading_part_normal_degree r 1 _ _ ?_
  refine IsWeightedHomogeneous.sum _ _ _ fun a _ => ?_
  have hv : normalVariableWeight n' k r (posOf n' s, Fin.castLE hrk a) = 1 :=
    if_pos ((normal_variable_iff_odd_index (fun h => hs ((posOf_even hn s).1 h)) (Fin.castLE hrk a)).mpr a.isLt)
  have h2 := (weighted_homog_zero_of_inT r _ (pairing_matrix_supported_tops (p := p) (O := O) Fr hrk hn s hA l a)).mul
    (isWeightedHomogeneous_X O (normalVariableWeight n' k r) (posOf n' s, Fin.castLE hrk a))
  rw [hv] at h2
  exact h2
end Formalism.MainNotions.G.WittFrameLocaliserOrders
