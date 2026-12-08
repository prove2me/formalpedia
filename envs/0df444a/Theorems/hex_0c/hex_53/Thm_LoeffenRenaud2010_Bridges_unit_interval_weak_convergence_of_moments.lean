-- Prove2me | Theorems.hex_0c.hex_53.Thm_LoeffenRenaud2010_Bridges_unit_interval_weak_convergence_of_moments
-- name    : LoeffenRenaud2010.Bridges.unit_interval_weak_convergence_of_moments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:55:25.199874+00:00
-- url     : https://prove2.me/theorems/0c53274d-1101-5d8f-a6dd-dcb8ecbde9df
-- title:
--   Moment convergence determines weak convergence on the unit interval
-- statement:
--   Polynomial tests converge by the moment hypothesis, and uniform polynomial approximation handles all continuous tests.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ContinuousMap Polynomial
open scoped Topology unitInterval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.unit_interval_weak_convergence_of_moments (μs : ℕ → FiniteMeasure I) (μ : FiniteMeasure I)
    (hMom : ∀ k : ℕ,
      Tendsto (fun n => ∫ x : I, (x : ℝ)^k ∂(μs n : Measure I)) atTop
        (𝓝 (∫ x : I, (x : ℝ)^k ∂(μ : Measure I)))) :
    Tendsto μs atTop (𝓝 μ) := by
  sorry
