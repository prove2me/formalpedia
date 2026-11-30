-- Prove2me | Theorems.hex_34.hex_19.Thm_PI_SwSandwichOfWork_chart_zero_eq_one_of_longWeylSq
-- name    : PI.SwSandwichOfWork.chart_zero_eq_one_of_longWeylSq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:35:02.456165+00:00
-- url     : https://prove2.me/theorems/34192009-b134-5066-8ee1-eb317cdc9986
-- title:
--   Sw Sandwich Of Work: chart zero eq one of long Weyl Sq
-- statement:
--   The Sw Sandwich Of Work construction uses the chart zero eq one of long Weyl Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SandwichChart/ChartZeroEqOneOfLongWeylSq.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SandwichChart/ChartZeroEqOneOfLongWeylSq.lean#L34-L35

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_1a.hex_92.Def_Formalism_PeriodIntegrals_SwSand
import Definitions.hex_02.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SandwichOfOfCharts
import Definitions.hex_e3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_UnrealifyRL
import Definitions.hex_a7.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_ChartZeroEqOneOfLongWeylSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Matrix Filter Topology Classical
open scoped ENNReal NNReal
open PI PI.SwSandwichOfWork
open PI.SwBig PI.SwSand
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {k r : ℕ}

theorem PI.SwSandwichOfWork.chart_zero_eq_one_of_longWeylSq (hW : LongWeylElementSquare) : PhiP k r 0 = 1 := by sorry
