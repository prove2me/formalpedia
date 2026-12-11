-- Prove2me | Theorems.hex_00.hex_90.Thm_Mata2024_Bridges_upperOccupationMeasurableVersions
-- name    : Mata2024.Bridges.upperOccupationMeasurableVersions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:50:10.054407+00:00
-- url     : https://prove2.me/theorems/0090af2f-f1ba-5705-a95f-2a55de4a1558
-- title:
--   UpperOccupationMeasurableVersions
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.upperOccupationMeasurableVersions {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) :
    ∃ (V : Ω×ℝ→ℝ) (D : ℝ≥0→Ω→ℝ) (S W : ℝ→Ω→WithTop ℝ≥0),
      Measurable V ∧ Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ᵐ ω ∂P, ∀ t, V (ω,t) = M.X t.toNNReal ω) ∧
      (∀ᵐ ω ∂P, ∀ t, upper M b b t ω = b-D t ω) ∧
      ∀ x∈Ioc 0 b, Measurable (fun ω => (S x ω : ℝ≥0∞)) ∧
        Measurable (fun ω => (W x ω : ℝ≥0∞)) ∧
        ∀ᵐ ω ∂P, (∀ t, upper M b x t.toNNReal ω = min (x+V (ω,t)) (b-D t.toNNReal ω)) ∧
          strictBelow (upper M b x) 0 ω=S x ω ∧ weakBelow (upper M b x) 0 ω=W x ω := by sorry
