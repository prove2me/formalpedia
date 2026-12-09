-- Prove2me | Theorems.hex_36.hex_28.Thm_Noba2021_Bridges_generatorExteriorContinuous
-- name    : Noba2021.Bridges.generatorExteriorContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:59:37.981021+00:00
-- url     : https://prove2.me/theorems/3628d9b8-d377-5abd-80d6-1d4bf7d511f8
-- title:
--   The candidate discounted generator is continuous on the closed exterior half-line
-- statement:
--   On the exterior its derivative and curvature are constant; in the zero-barrier BV case use global uncompensated jump continuity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_d3.hex_1e.Thm_Noba2021_Bridges_bvUncompensatedJumpContinuousGlobal
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.generatorExteriorContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e) (a q : ℝ)
    (ha : ¬BV M → 0<a) (hD : ∀ x≥a, d x=1 ∧ e x=0) :
    ContinuousOn (fun x => generator M w d e x-q*w x) (Ici a) := by sorry
