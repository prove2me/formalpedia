-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_sw_other
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:52:50.929108+00:00
-- url     : https://prove2.me/submissions/caca3907-d756-4613-a488-3526c8bb8bc3

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds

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
theorem _root_.solution {n : ℕ} (mu : Fin n → ℕ) {j k : Fin n} (hk : k ≠ j) (hk' : k ≠ pie_pr j) :
    pie_sw mu j k = mu k := by
  unfold pie_sw
  first
  | rw [Function.update_of_ne hk, Function.update_of_ne hk']
  | rw [Function.update_noteq hk, Function.update_noteq hk']
end Formalism.MainNotions.G.GLWeightTheory
