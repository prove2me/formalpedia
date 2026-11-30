-- Prove2me | Theorems.hex_30.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_eval_multiplication_jacobian
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.eval_multiplication_jacobian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:14:56.938132+00:00
-- url     : https://prove2.me/theorems/301d0610-b150-5d0c-bd6c-26f3526e720a
-- title:
--   Lifted Coordinate Evaluation: eval multiplication jacobian
-- statement:
--   The Lifted Coordinate Evaluation construction uses the eval multiplication jacobian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L220-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L220-L227

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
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
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.eval_multiplication_jacobian (Y : FBChart C V O dd) (n : ℕ) (k m : Fin dd) :
    evl Y n (J2 Y.B.G k m) = ev ![mm2 Y.B.G n] (JF Y.B.G k m) := by sorry
