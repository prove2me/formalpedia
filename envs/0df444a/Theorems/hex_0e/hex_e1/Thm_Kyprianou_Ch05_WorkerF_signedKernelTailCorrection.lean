-- Prove2me | Theorems.hex_0e.hex_e1.Thm_Kyprianou_Ch05_WorkerF_signedKernelTailCorrection
-- name    : Kyprianou.Ch05.WorkerF.signedKernelTailCorrection
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:36:09.296935+00:00
-- url     : https://prove2.me/theorems/0ee1c625-a3bb-4058-afe5-f890544fd522
-- title:
--   signedKernelTailCorrection
-- statement:
--   Signed Laplace convergence makes all corrected positive tails nonnegative. Removing their positive exponential factor and sending the threshold to infinity forces the constant coefficient to be nonnegative, so the correction measure has zero positive tails.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.signedKernelTailCorrection
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ) (C : ℝ≥0)
    (a c r : ℝ) (ha : 0 < a) (J : ℝ → ℝ)
    (hJ : Tendsto J atTop (nhds 0))
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hB : (B : Measure ℝ) (Iio 0) = 0) (hD : (D : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))))
    (hAtom : ∀ u : ℝ, 0 < u → (B : Measure ℝ) {u} = 0)
    (hBt : ∀ u : ℝ, 0 < u → ((B : Measure ℝ) (Ioi u)).toReal =
      Real.exp (-a*u)*(max c 0+r*J u))
    (hDt : ∀ u : ℝ, 0 < u → ((D : Measure ℝ) (Ioi u)).toReal =
      Real.exp (-a*u)*max (-c) 0) :
    0 ≤ c ∧ ∀ u : ℝ, 0 < u →
      Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
        (nhds (((B : Measure ℝ) (Ioi u)).toReal)) := by
  sorry
