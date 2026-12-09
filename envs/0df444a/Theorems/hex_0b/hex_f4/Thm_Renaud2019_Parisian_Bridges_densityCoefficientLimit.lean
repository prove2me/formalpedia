-- Prove2me | Theorems.hex_0b.hex_f4.Thm_Renaud2019_Parisian_Bridges_densityCoefficientLimit
-- name    : Renaud2019.Parisian.Bridges.densityCoefficientLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:18.52768+00:00
-- url     : https://prove2.me/theorems/0bf407bb-73d4-58f2-8dd3-9c37f98e0937
-- title:
--   Upper potential density converges on a bounded window
-- statement:
--   The density coefficients converge, and on the finite window the integrands are all bounded by the same upper-scale constant.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.densityCoefficientLimit {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (A B : E → ℝ) (hA : Measurable A) (hB : Measurable B)
    (F : E → ℝ≥0∞) (hF : Measurable F) (hF1 : ∀ᵐ y ∂μ, F y ≤ 1)
    (C : ℝ) (hC : ∀ᵐ y ∂μ, 0 ≤ A y ∧ A y ≤ C ∧ 0 ≤ B y)
    (s : ℕ → ℝ) (ss : ℝ) (hs : Tendsto s atTop (𝓝 ss)) (hs1 : ∀ n, s n ≤ 1) :
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (s n*A y-B y)*F y ∂μ) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (ss*A y-B y)*F y ∂μ)) := by sorry
