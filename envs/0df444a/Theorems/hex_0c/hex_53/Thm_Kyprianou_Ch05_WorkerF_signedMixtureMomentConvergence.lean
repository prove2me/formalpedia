-- Prove2me | Theorems.hex_0c.hex_53.Thm_Kyprianou_Ch05_WorkerF_signedMixtureMomentConvergence
-- name    : Kyprianou.Ch05.WorkerF.signedMixtureMomentConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:37:11.051295+00:00
-- url     : https://prove2.me/theorems/0c53b1cc-c341-4112-894e-1bca371ef6c6
-- title:
--   signedMixtureMomentConvergence
-- statement:
--   Transfer real transform convergence to nonnegative integrals and add the negative-coefficient correction measure. The positive and negative parts of the coefficient recombine algebraically.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.signedMixtureMomentConvergence
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ)
    (L : ℝ → ℝ → ℝ) (q k : ℝ → ℝ) (m c r : ℝ)
    (hL : ∀ b : ℝ, 0 ≤ b → Tendsto (L b) atTop
      (nhds (m+c*q b+r*k b)))
    (hn : ∀ b : ℝ, 0 ≤ b → 0 ≤ m+c*q b+r*k b)
    (hq : ∀ b : ℝ, 0 ≤ b → 0 ≤ q b)
    (hN : ∀ b : ℝ, 0 ≤ b → ∀ᶠ x in atTop,
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) =
        ENNReal.ofReal (L b x))
    (hB : ∀ b : ℝ, 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(B : Measure ℝ)) =
        ENNReal.ofReal (m+max c 0*q b+r*k b))
    (hD : ∀ b : ℝ, 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(D : Measure ℝ)) =
        ENNReal.ofReal (max (-c) 0*q b)) :
    ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))) := by
  sorry
