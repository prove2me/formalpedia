-- Prove2me | Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
-- name    : Mata2024.Bridges.positiveBarrierCashFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:55.940177+00:00
-- url     : https://prove2.me/theorems/385ed697-3375-5bf7-b0e3-a46fcc4bb2aa
-- title:
--   positiveBarrierCashFromUnitMoment
-- statement:
--   Both discounted regulators of a positive finite barrier are finite under the unit moment assumption.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.positiveBarrierCashFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : 0 < a) :
    Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧
      injectionNPV P q (barrier M a x) < ⊤ := by sorry
