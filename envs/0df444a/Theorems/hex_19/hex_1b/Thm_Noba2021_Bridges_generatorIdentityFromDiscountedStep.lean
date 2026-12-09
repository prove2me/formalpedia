-- Prove2me | Theorems.hex_19.hex_1b.Thm_Noba2021_Bridges_generatorIdentityFromDiscountedStep
-- name    : Noba2021.Bridges.generatorIdentityFromDiscountedStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:34:24.512926+00:00
-- url     : https://prove2.me/theorems/191bb14b-c043-5788-8b02-d24183af4531
-- title:
--   Interior generator identity from a discounted expectation residual
-- statement:
--   The un-discounted small-time generator expansion and the vanishing discounted stopped error imply the exact generator equation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.generatorIdentityFromDiscountedStep (T : ℝ → ℝ) (w Γ q : ℝ)
    (a b : ℝ → ℝ)
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0))
    (hApprox : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |T t-w-t*Γ| ≤ t*a t)
    (hHarmonic : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |Real.exp (-q*t)*T t-w| ≤ t*b t) :
    Γ-q*w=0 := by sorry
