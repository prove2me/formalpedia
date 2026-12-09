-- Prove2me | Theorems.hex_3c.hex_21.Thm_Noba2021_Bridges_uniformPayoffSmoothingExpectationLimit
-- name    : Noba2021.Bridges.uniformPayoffSmoothingExpectationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:38.90523+00:00
-- url     : https://prove2.me/theorems/3c212cc0-a82a-5538-a0c8-790c5f838a05
-- title:
--   Uniform payoff smoothing commutes with the expected terminal value
-- statement:
--   Use the uniform approximation error as the direct L1 bound on a probability space.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.uniformPayoffSmoothingExpectationLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (V : Ω → ℝ) (w : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hW : Integrable (fun ω => w (V ω)) P)
    (hG : ∀ n, AEStronglyMeasurable (fun ω => G n (V ω)) P)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0)) (h : ∀ n, ∀ᵐ ω ∂P, |G n (V ω)-w (V ω)|≤C n) :
    Tendsto (fun n => ∫ ω,G n (V ω) ∂P) atTop (𝓝 (∫ ω,w (V ω) ∂P)) := by sorry
