-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_ms_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:07.903574+00:00
-- url     : https://prove2.me/submissions/73af6de4-625e-4d59-886f-92bcafdbe969

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {a a' : ℕ} (h : a < a') (h' : a' < (bf_MS T r u t).card) :
    bf_ms T r u t a < bf_ms T r u t a' := by
  unfold bf_ms; rw [dif_pos (lt_trans h h'), dif_pos h']
  exact ((bf_MS T r u t).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 h)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
