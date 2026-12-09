-- Prove2me | Theorems.hex_1b.hex_9b.Thm_Noba2021_Bridges_finiteJumpGaussianStepCombination
-- name    : Noba2021.Bridges.finiteJumpGaussianStepCombination
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:07:31.970839+00:00
-- url     : https://prove2.me/theorems/1b9b0bc2-7f22-5dc5-9716-4780c425f8b0
-- title:
--   Uniform first-order expansion after adding independent Gaussian and finite jumps
-- statement:
--   Integrate the finite-jump step conditional on the Gaussian shift. A Lipschitz jump generator makes replacing the shifted generator by its starting value cost only time times the mean absolute Gaussian shift.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteJumpGaussianStepCombination (μ J : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure J]
    (w G B : ℝ → ℝ) (t ρ E : ℝ) (ht : 0≤t) (hρ : 0≤ρ) (hE : 0≤E)
    (LG : ℝ≥0) (hB : LipschitzWith LG B) (hμ : Integrable (fun y : ℝ => y) μ)
    (hW : ∀ x, Integrable (fun y => w (x+y)) μ)
    (hF : ∀ x, Integrable (fun p : ℝ × ℝ => w (x+p.1+p.2)) (μ.prod J))
    (hG : ∀ x, |(∫ y, w (x+y) ∂μ)-w x-t*G x|≤E)
    (hJ : ∀ y, |(∫ z, w (y+z) ∂J)-w y-t*B y|≤ρ) :
    ∀ x, |(∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod J))-w x-t*(G x+B x)| ≤
      E+ρ+t*(LG:ℝ)*(∫ y, |y| ∂μ) := by sorry
