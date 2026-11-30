-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_posOf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:38:49.200384+00:00
-- url     : https://prove2.me/submissions/bb005c8a-9f8a-4384-847f-148e9ce24dac

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val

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
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (y : ℤ) : posOf n' (y + n') = posOf n' y := by
  apply Fin.ext
  have h1 := posOf_val n' (y + n')
  have h2 := posOf_val n' y
  rw [Int.add_emod_right] at h1
  have : ((posOf n' (y + n')).val : ℤ) = ((posOf n' y).val : ℤ) := by rw [h1, h2]
  exact_mod_cast this
end Formalism.MainNotions.G.WittFrameLocaliserOrders
