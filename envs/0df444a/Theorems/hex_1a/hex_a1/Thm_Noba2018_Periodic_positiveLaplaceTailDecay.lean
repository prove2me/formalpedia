-- Prove2me | Theorems.hex_1a.hex_a1.Thm_Noba2018_Periodic_positiveLaplaceTailDecay
-- name    : Noba2018.Periodic.positiveLaplaceTailDecay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:05:02.275053+00:00
-- url     : https://prove2.me/theorems/1aa156ad-ee79-5da8-8c10-421a52aac125
-- title:
--   positive Laplace Tail Decay
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The shifted nonnegative W''' contribution decreases with the Laplace tilt and
vanishes at infinite tilt. Only one integrable positive tilt is required. -/

theorem Noba2018.Periodic.positiveLaplaceTailDecay (μ : Measure ℝ) (f : ℝ → ℝ) (b θ₀ : ℝ)
    (hf : ∀ y > b, 0 ≤ f y)
    (hI : IntegrableOn (fun y => Real.exp (-θ₀*(y-b))*f y) (Ioi b) μ) :
    AntitoneOn (fun θ : ℝ => ∫ y in Ioi b, Real.exp (-θ*(y-b))*f y ∂μ) (Ici θ₀) ∧
    Tendsto (fun θ : ℝ => ∫ y in Ioi b, Real.exp (-θ*(y-b))*f y ∂μ) atTop (𝓝 0) := by sorry
