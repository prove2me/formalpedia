-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_first_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:28:33.227333+00:00
-- url     : https://prove2.me/submissions/8fd7487a-2a17-4637-965c-b04316321d8f

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp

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
theorem _root_.solution (i : Fin dd) (f : PS C 2 dd) : pderiv C ((2 : Fin 3), i) (ev (n := 3) ![pt C dd 0, pt C dd 1] f) = 0 := by
  rw [pderiv_eval_pair (z0_pp 0 1)]
  have e : ∀ k : Fin 2, ∀ j, pderiv C ((2 : Fin 3), i) ((![pt C dd 0, pt C dd 1] : Fin 2 → Pt C 3 dd) k j) = 0 := by
    intro k j; fin_cases k
    · exact pderiv_X_of_ne (by simp)
    · exact pderiv_X_of_ne (by simp)
  simp only [e, mul_zero, Finset.sum_const_zero, add_zero]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
