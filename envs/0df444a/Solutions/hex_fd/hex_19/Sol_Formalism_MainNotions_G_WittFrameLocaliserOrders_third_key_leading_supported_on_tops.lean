-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.third_key_leading_supported_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:37.724134+00:00
-- url     : https://prove2.me/submissions/2aea731b-4c6d-4e98-ac4b-5c38191596a6

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_17.hex_bb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_supported_fraction_field
import Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
import Theorems.hex_55.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_row_power_supported_on_tops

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
theorem _root_.solution (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ)
    (hs : posOf n' s ∈ Fr.TT) (hA : RowsEvenTopsBefore Fr s) (l : Fin r) : OnTops Fr (pairingKeyLeadingPart p w Fr hrk s l) :=
  onTops_of_supported Fr (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (map_supported_fraction_field _ _
    (show (∑ a : Fin r, topPairingMatrix p O Fr hrk s l a * X (posOf n' s, Fin.castLE hrk a)) ∈
        supported O {v : TV n' k | v.1 ∈ Fr.TT} from
      Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ (row_power_supported_on_tops Fr hrk s hA l a) (X_mem_supported.mpr hs))))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
