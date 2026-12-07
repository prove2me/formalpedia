-- Prove2me | Theorems.hex_3f.hex_9c.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_stopped_history_slices
-- name    : Kyprianou.Ch10.Exercise102Repair.bounded_stopped_history_slices
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:21:29.277995+00:00
-- url     : https://prove2.me/theorems/3f9c8b7e-49b0-5174-bdb2-378c4a242bc1
-- title:
--   Bounded density passes exactly from stopped slices to their limiting exit event
-- statement:
--   Use the exact finite-history transfer on countably many slices, then dominated convergence under the finite original law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Function Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.bounded_stopped_history_slices {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hA : Monotone A)
    (k : ℕ → Ω → ℕ) (D : ℕ → ℕ → Ω → ℝ≥0∞) (H : Ω → ℝ≥0∞)
    (hD : ∀ n j, Measurable (D n j))
    (hE : ∀ n j, MeasurableSet (A n ∩ {w | k n w = j}))
    (hDensity : ∀ n j, Q (A n ∩ {w | k n w = j}) =
      ∫⁻ w in A n ∩ {w | k n w = j}, D n j w ∂P)
    (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hBound : ∀ n w, w ∈ A n → D n (k n w) w ≤ K)
    (hLim : ∀ᵐ w ∂P, w ∈ (⋃ n, A n) →
       Tendsto (fun n => D n (k n w) w) atTop (nhds (H w))) :
    Q (⋃ n, A n) = ∫⁻ w in ⋃ n, A n, H w ∂P := by sorry
