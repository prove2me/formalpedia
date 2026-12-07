-- Prove2me | Theorems.hex_32.hex_f5.Thm_id_law_levy_khintchine
-- name    : id_law_levy_khintchine
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T10:42:41.629048+00:00
-- url     : https://prove2.me/theorems/32f57f80-d043-5ea8-bd28-d00b9c0a3350
-- title:
--   Law-level Levy-Khintchine representation for infinitely divisible laws on R>=0
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb{R}_{\ge 0}$ that is infinitely divisible, in the sense that for every $n \ge 1$ there is a probability measure $\mu_n$ with $\mu = \mu_n^{*n}$ (the $n$-fold convolution power), and suppose its Laplace transform $L(\theta) = \int e^{-\theta z}\,\mu(dz)$ is strictly positive for every $\theta \ge 0$, so that the Laplace exponent $v(\theta) = -\log L(\theta)$ is finite. Then $\mu$ is the law of a subordinator at time $1$: there exist a drift $d \ge 0$ and a measure $\nu$ on $\mathbb{R}_{\ge 0}$ with $\nu(\{0\}) = 0$ and $\int (1 \wedge z^2)\,\nu(dz) < \infty$ and $\int (1 \wedge z)\,\nu(dz) < \infty$ such that for all $\theta \ge 0$
--
--   $$v(\theta) = d\theta + \int (1 - e^{-\theta z})\,\nu(dz).$$
--
--   This is the law-level L\u00e9vy--Khintchine formula for nonnegatively supported infinitely divisible laws (Sato, Theorem 21.5). There is no Gaussian term: an infinitely divisible law on $\mathbb{R}_{\ge 0}$ is a subordinator law. The strong integrability condition $\int (1 \wedge z)\,\nu(dz) < \infty$ is the genuine subordinator L\u00e9vy condition; it is what makes the integral $\int (1 - e^{-\theta z})\,\nu(dz)$ finite, and it is the form downstream arguments consume.
--
--   **Formalization Note** The convolution power is the StochLean recursion `Measure.iteratedConv`; the hypothesis is `ProbabilityTheory.IsInfinitelyDivisible`. The Laplace transform is an extended-nonnegative integral, converted to a real number before taking the logarithm; the right-hand integral is a real Bochner integral.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (a.1)/(d); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem id_law_levy_khintchine
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hID : ProbabilityTheory.IsInfinitelyDivisible μ)
    (hpos : ∀ θ : ℝ≥0,
      0 < ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ) :
    ∃ d : ℝ≥0, ∃ ν : Measure ℝ≥0,
      ν {0} = 0 ∧
      (∫⁻ z : ℝ≥0, min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ 2) ∂ν) < ⊤ ∧
      (∫⁻ z : ℝ≥0, min (1 : ℝ≥0∞) (z : ℝ≥0∞) ∂ν) < ⊤ ∧
      ∀ θ : ℝ≥0,
        -Real.log (∫⁻ z : ℝ≥0,
          ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal
          = (d : ℝ) * (θ : ℝ) +
            ∫ z : ℝ≥0, (1 - Real.exp (-(θ : ℝ) * (z : ℝ))) ∂ν := by sorry
