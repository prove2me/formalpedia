-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.group_law_jacobian_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:23:02.575133+00:00
-- url     : https://prove2.me/submissions/7dd2c1de-0278-4b8c-a330-a430745b871b

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_68.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_two_points
import Theorems.hex_08.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_eval_lifted_coordinate
import Theorems.hex_79.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_zero
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution (G : FGLaw C dd) (k i : Fin dd) :
    J2 G k i = ev (n := 2) ![P0, 0] (pderiv C ((1 : Fin 2), i) (G.F k)) := by
  unfold J2 JF
  rw [lift_eval_two_points constant_zero_first_then_zero]
  congr 1
  funext k' j
  fin_cases k'
  · exact eval_lifted_coordinate j
  · exact lift_eval_zero j
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
