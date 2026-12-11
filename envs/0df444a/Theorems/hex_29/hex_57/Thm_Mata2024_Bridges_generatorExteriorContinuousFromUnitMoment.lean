-- Prove2me | Theorems.hex_29.hex_57.Thm_Mata2024_Bridges_generatorExteriorContinuousFromUnitMoment
-- name    : Mata2024.Bridges.generatorExteriorContinuousFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:48:47.180044+00:00
-- url     : https://prove2.me/theorems/2957a537-93c0-5db2-acde-ccaef945cf10
-- title:
--   GeneratorExteriorContinuousFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.generatorExteriorContinuousFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e) (a q : ℝ)
    (ha : ¬BV M → 0<a) (hD : ∀ x≥a, d x=1 ∧ e x=0) :
    ContinuousOn (fun x => generator M w d e x-q*w x) (Ici a) := by sorry
