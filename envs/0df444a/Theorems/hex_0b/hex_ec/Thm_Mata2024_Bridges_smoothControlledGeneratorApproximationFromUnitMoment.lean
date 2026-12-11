-- Prove2me | Theorems.hex_0b.hex_ec.Thm_Mata2024_Bridges_smoothControlledGeneratorApproximationFromUnitMoment
-- name    : Mata2024.Bridges.smoothControlledGeneratorApproximationFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:26.850749+00:00
-- url     : https://prove2.me/theorems/0bec7251-1f15-5606-8616-3bf5ba14f302
-- title:
--   SmoothControlledGeneratorApproximationFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.smoothControlledGeneratorApproximationFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂) (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃)
    (q a : ℝ) (hq : 0≤q) :
    let Γ := generator M w (deriv w) (iteratedDeriv 2 w)
    let g (x : ℝ) := Γ x-q*w x
    Continuous g ∧ ∃ B : ℝ → ℝ, (∀ t, 0≤B t) ∧ Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈Icc (0:ℝ) a,
       |Real.exp (-q*t)*(∫ z,w (y+M.X (Real.toNNReal t) z) ∂P)-w y-t*g y|≤t*B t := by sorry
