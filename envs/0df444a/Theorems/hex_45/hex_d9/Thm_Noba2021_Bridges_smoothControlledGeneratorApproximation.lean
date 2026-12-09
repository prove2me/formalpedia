-- Prove2me | Theorems.hex_45.hex_d9.Thm_Noba2021_Bridges_smoothControlledGeneratorApproximation
-- name    : Noba2021.Bridges.smoothControlledGeneratorApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:20.697664+00:00
-- url     : https://prove2.me/theorems/45d96ad6-c895-50e1-b4f3-e63eeddb583b
-- title:
--   Smooth generator is continuous with a discounted uniform one-step estimate
-- statement:
--   It is a uniform limit of continuous free semigroup difference quotients. Discounting preserves the uniform rate on a compact reserve band.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_f7.hex_7b.Thm_Noba2021_Bridges_discountedUniformGeneratorError
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smoothControlledGeneratorApproximation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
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
