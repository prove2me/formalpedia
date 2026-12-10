-- Prove2me | Theorems.hex_1e.hex_c0.Thm_Mata2024_Bridges_levyPositiveBarrierBoundFromUnitMoment
-- name    : Mata2024.Bridges.levyPositiveBarrierBoundFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:50.612091+00:00
-- url     : https://prove2.me/theorems/1ec0e49d-b351-5e1d-b343-b7c61df9c8fb
-- title:
--   levyPositiveBarrierBoundFromUnitMoment
-- statement:
--   At any positive barrier, the expected cumulative regulators grow at most linearly in time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.levyPositiveBarrierBoundFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a x : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℕ,
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).L (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) ∧
      (∫⁻ ω, ENNReal.ofReal ((barrier M a x).R (T:ℝ≥0) ω) ∂P) ≤
          ENNReal.ofReal (|x|+a/4+B*(T:ℝ)) := by sorry
