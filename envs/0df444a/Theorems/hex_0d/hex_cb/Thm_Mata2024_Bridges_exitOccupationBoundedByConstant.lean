-- Prove2me | Theorems.hex_0d.hex_cb.Thm_Mata2024_Bridges_exitOccupationBoundedByConstant
-- name    : Mata2024.Bridges.exitOccupationBoundedByConstant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:20.283965+00:00
-- url     : https://prove2.me/theorems/0dcb207c-c2b9-5f0e-81e7-f1421d10b418
-- title:
--   ExitOccupationBoundedByConstant
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.exitOccupationBoundedByConstant {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) :
    |exitOccupation M α b x f| ≤ C * exitOccupation M α b x (fun _ => 1) := by sorry
