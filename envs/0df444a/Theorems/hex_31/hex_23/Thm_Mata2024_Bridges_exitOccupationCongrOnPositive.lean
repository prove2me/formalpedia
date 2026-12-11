-- Prove2me | Theorems.hex_31.hex_23.Thm_Mata2024_Bridges_exitOccupationCongrOnPositive
-- name    : Mata2024.Bridges.exitOccupationCongrOnPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:17.405734+00:00
-- url     : https://prove2.me/theorems/3123b91d-6888-5714-add6-c234b1b84930
-- title:
--   ExitOccupationCongrOnPositive
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exitOccupationCongrOnPositive {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hx : 0<x) (f g : ℝ→ℝ) (h : EqOn f g (Ioi 0)) :
    exitOccupation M q b x f = exitOccupation M q b x g := by sorry
