-- Prove2me | Theorems.hex_17.hex_82.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_exhaustion_stopped_density
-- name    : Kyprianou.Ch10.Exercise102Repair.bounded_exhaustion_stopped_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:39:53.143486+00:00
-- url     : https://prove2.me/theorems/1782198e-d50b-5c15-8b75-dc01a0ab129c
-- title:
--   A bounded stopped density transfers exactly along an increasing exhaustion
-- statement:
--   Apply dominated convergence to the restricted densities and continuity from below to their event probabilities.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.bounded_exhaustion_stopped_density {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : Monotone A)
    (F : ℕ → Ω → ℝ≥0∞) (D : Ω → ℝ≥0∞)
    (hm : ∀ n, Measurable ((A n).indicator (F n))) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hBound : ∀ n w, w ∈ A n → F n w ≤ K)
    (hExact : ∀ n, Q (A n) = ∫⁻ w in A n, F n w ∂P)
    (hSets : ∀ n, MeasurableSet (A n))
    (hLim : ∀ᵐ w ∂P, w ∈ (⋃ n, A n) →
       Tendsto (fun n => F n w) atTop (nhds (D w))) :
    Q (⋃ n, A n) = ∫⁻ w in ⋃ n, A n, D w ∂P := by sorry
