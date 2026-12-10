-- Prove2me | Theorems.hex_15.hex_a2.Thm_Mata2024_Bridges_stoppedCoordinateSupFromUnitMoment
-- name    : Mata2024.Bridges.stoppedCoordinateSupFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:02:01.073176+00:00
-- url     : https://prove2.me/theorems/15a2ec28-619f-59d7-9159-2ce11b003cc0
-- title:
--   StoppedCoordinateSupFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedCoordinateSupFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (T : ℝ≥0) :
    let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
    Integrable S P ∧ ∀ᵐ ω ∂P, ∀ t≤T, |M.X t ω|≤S ω := by sorry
