-- Prove2me | Theorems.hex_39.hex_d6.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_point_third
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.constant_zero_point_third
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:14:53.466365+00:00
-- url     : https://prove2.me/theorems/39d62ca0-e949-50cd-a1de-c1c5c240b766
-- title:
--   Lifted Coordinate Evaluation: constant zero point third
-- statement:
--   The Lifted Coordinate Evaluation construction uses the constant zero point third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L87-L91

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

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.constant_zero_point_third (P : Pt C 3 dd) (hP : ∀ j, constantCoeff (P j) = 0) :
    Z0 (![P, pt C (n := 3) dd 2] : Fin 2 → Pt C 3 dd) := by sorry
