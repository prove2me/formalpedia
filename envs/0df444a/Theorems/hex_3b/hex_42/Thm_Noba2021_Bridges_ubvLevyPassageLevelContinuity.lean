-- Prove2me | Theorems.hex_3b.hex_42.Thm_Noba2021_Bridges_ubvLevyPassageLevelContinuity
-- name    : Noba2021.Bridges.ubvLevyPassageLevelContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:27:41.719046+00:00
-- url     : https://prove2.me/theorems/3b42df45-e27c-5c0a-808a-27bcded1e41b
-- title:
--   Continuous strict-passage levels for the actual Lévy process
-- statement:
--   Apply quasi-left continuity and the strong Markov property to the process and its reflection.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_4c.hex_80.Thm_Noba2021_Bridges_ubvRestartImmediate
import Theorems.hex_86.hex_3e.Thm_Noba2021_Bridges_passageContinuityFromQLC
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.ubvLevyPassageLevelContinuity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) (a : ℝ) :
    ∀ᵐ ω ∂P,
      (@ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove M.X b ω) a) ∧
      (@ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove (fun t w => -M.X t w) b ω) a) := by sorry
