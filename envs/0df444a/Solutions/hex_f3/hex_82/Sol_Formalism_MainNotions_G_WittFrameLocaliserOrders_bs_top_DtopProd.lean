-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_DtopProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:01.650906+00:00
-- url     : https://prove2.me/submissions/e7863359-2aae-4c7a-81bb-aeb57cf22f72

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d1.hex_0e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_det_mem
import Theorems.hex_cf.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_top_xg
import Theorems.hex_62.hex_70.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_top_Arow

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
variable {r : ℕ} (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (mu : ℕ) :
    DtopProd p n' O Fr hrk g mu ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} :=
  prod_mem fun s hs => pow_mem (bs_det_mem _ _ fun l b => pow_mem (bs_top_xg Fr g _ (bs_top_Arow Fr s hs _) _) _) _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
