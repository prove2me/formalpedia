-- Prove2me | Theorems.hex_39.hex_8a.Thm_Renaud2019_Parisian_Bridges_expectedMaskedInitialPayoff
-- name    : Renaud2019.Parisian.Bridges.expectedMaskedInitialPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:49:11.03159+00:00
-- url     : https://prove2.me/theorems/398a22e8-3d34-53a9-9c41-cb19dca03826
-- title:
--   Expected masked payoff converges from the right at zero
-- statement:
--   Bound by one and use pointwise right-limit payoff, initial occupation discount, and eventual mask membership to pass the limit under expectation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.expectedMaskedInitialPayoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Set Ω) (hS : ∀ s, MeasurableSet (S s))
    (B U : ℝ → Ω → ℝ) (U₀ : Ω → ℝ)
    (hmB : ∀ s, Measurable (B s)) (hmU : ∀ s, Measurable (U s))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (f : ℝ → ℝ)
    (hf : Continuous f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinit : ∀ᵐ ω ∂P, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧
      Tendsto (fun s => U s ω) (𝓝[>] (0:ℝ)) (𝓝 (U₀ ω)) ∧
      Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun s => ∫ ω in S s, B s ω*f (U s ω) ∂P) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω,f (U₀ ω) ∂P)) := by sorry
