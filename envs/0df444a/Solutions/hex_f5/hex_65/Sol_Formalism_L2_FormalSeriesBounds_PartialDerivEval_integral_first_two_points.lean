-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.integral_first_two_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:23.811548+00:00
-- url     : https://prove2.me/submissions/6c2a5856-f288-4800-92fd-a7762e6bf41e

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution : ∀ k i, IntS V ((![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) k i) := by
  intro k i; fin_cases k
  · exact intS_X _
  · exact intS_X _
  · exact intS_zero
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
