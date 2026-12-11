-- Prove2me | Theorems.hex_33.hex_87.Thm_Mata2024_Bridges_upperInteriorOccupationOrder
-- name    : Mata2024.Bridges.upperInteriorOccupationOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:07.472004+00:00
-- url     : https://prove2.me/theorems/338707b4-a876-5fe2-9428-d0067d7a7f69
-- title:
--   UpperInteriorOccupationOrder
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperInteriorOccupationOrder {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b α C x y : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (hx : x∈Ioc 0 b) (hy : y∈Ioc 0 b) (hxy : x≤y)
    (f : ℝ→ℝ) (hf : Monotone f) (hn : ∀ t, 0≤f t) (hB : ∀ t, ‖f t‖≤C) (weak : Bool) :
    let A (z : ℝ) := occupation P α (upper M b z)
      (if weak then weakBelow (upper M b z) 0 else strictBelow (upper M b z) 0) f
    0 ≤ A x ∧ A x ≤ A y := by sorry
