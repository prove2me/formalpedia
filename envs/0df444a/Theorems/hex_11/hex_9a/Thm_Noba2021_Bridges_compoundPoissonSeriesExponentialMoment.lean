-- Prove2me | Theorems.hex_11.hex_9a.Thm_Noba2021_Bridges_compoundPoissonSeriesExponentialMoment
-- name    : Noba2021.Bridges.compoundPoissonSeriesExponentialMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:34:32.138595+00:00
-- url     : https://prove2.me/theorems/119a9a2e-21b3-533e-9eef-80560ac35c47
-- title:
--   Exact exponential moment for the finite compound-Poisson distribution
-- statement:
--   Sum the exact Poisson convolution mixture to obtain the usual exponent for a finite jump component.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_74.hex_39.Thm_Noba2021_Bridges_convolutionExponentialMomentProduct
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compoundPoissonSeriesExponentialMoment (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0)
    (θ : ℝ) (M : ℝ) (hM : 0≤M)
    (hμ : (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂μ)=ENNReal.ofReal M) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂Measure.sum N)=ENNReal.ofReal (Real.exp ((r:ℝ)*(M-1))) := by sorry
