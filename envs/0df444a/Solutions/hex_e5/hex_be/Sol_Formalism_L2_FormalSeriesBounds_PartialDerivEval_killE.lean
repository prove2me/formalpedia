-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.killE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:12.683052+00:00
-- url     : https://prove2.me/submissions/10e4d093-ef16-49fd-ac77-f93baeead35b

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_c5.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constant_zero_first_two_points
import Theorems.hex_7e.hex_73.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_last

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
theorem _root_.solution (A : Pt C 3 dd) (A' : Pt C 2 dd) (hA0 : ∀ j, constantCoeff (A j) = 0)
    (hA : ∀ j, ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (A j) = A' j) (f : PS C 2 dd) :
    ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (ev (n := 3) ![A, pt C dd 2] f) =
      ev (n := 2) ![A', 0] f := by
  rw [ev_ev (constant_zero_point_third A hA0) constant_zero_first_two_points]
  congr 1
  funext k j
  fin_cases k
  · exact hA j
  · exact eval_first_two_points_last j
where
  constant_zero_point_third (A : Pt C 3 dd) (hA0 : ∀ j, constantCoeff (A j) = 0) : Z0 (![A, pt C dd 2] : Fin 2 → Pt C 3 dd) := by
    intro k i; fin_cases k
    · exact hA0 i
    · exact z0_pt _ _
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
