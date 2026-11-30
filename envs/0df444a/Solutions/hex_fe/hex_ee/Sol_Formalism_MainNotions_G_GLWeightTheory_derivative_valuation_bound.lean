-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.derivative_valuation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:15.274294+00:00
-- url     : https://prove2.me/submissions/82cde9d5-9a21-4d18-986f-dea8ec144ed5

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Theorems.hex_f8.hex_5b.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_vecDeg_le
import Theorems.hex_9c.hex_49.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_covDeg_le
import Theorems.hex_4b.hex_83.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_valS
import Theorems.hex_a0.hex_65.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_op_lam1S

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) : DerivativeValuationBound D := by
  unfold DerivativeValuationBound
  intro R _ ι _ LL n _ S F al be
  exact ⟨flt_op_valS LL S F al be _ (add_le_add (flt_covDeg_le LL S al) (flt_vecDeg_le LL S be)),
    flt_op_lam1S LL S F al be _ (add_le_add (flt_vecDeg_le LL S al) (flt_covDeg_le LL S be)),
    flt_op_valS LL S F al be _ le_rfl, flt_op_lam1S LL S F al be _ le_rfl⟩
end Formalism.MainNotions.G.GLWeightTheory
