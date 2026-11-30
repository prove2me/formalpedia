-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:37:08.259221+00:00
-- url     : https://prove2.me/submissions/e7cd57b0-a88f-4833-957e-578711ef26ec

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r)
local notation "PP" => MvPolynomial (TV n' k) (KK O)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (h : MvPolynomial (TV n' k) O) (hh : h ∈ supported O (bc_St Fr k)) :
    bc_IT Fr (MvPolynomial.map (algebraMap O (KK O)) h) := by
  rw [mem_supported] at hh
  exact ⟨h, fun v hv => (hh (Finset.mem_coe.2 hv)).1, fun v hv => (hh (Finset.mem_coe.2 hv)).2, rfl⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
