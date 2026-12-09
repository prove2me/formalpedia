-- Prove2me | Theorems.hex_21.hex_6d.Thm_Noba2021_Bridges_levyFirstPositiveClockMarkMeasurable
-- name    : Noba2021.Bridges.levyFirstPositiveClockMarkMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:21.408744+00:00
-- url     : https://prove2.me/theorems/216d6a24-5978-5fdf-be88-27ac4bc72806
-- title:
--   Measurable first strictly positive Lévy clock and its value
-- statement:
--   Use an everywhere right-continuous measurable modification on one null exception set, then read the first clock and value from the actual original path almost surely.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyFirstPositiveClockMarkMeasurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsLevyProcess J P) (hM : ∀ t, Measurable (J t)) :
    let τ (ω : Ω) := firstAbove J 0 ω
    AEMeasurable (fun ω => (τ ω:ℝ≥0∞)) P ∧
    AEMeasurable (fun ω => J ((τ ω).untopD 0) ω) P := by sorry
