-- Prove2me | Theorems.hex_0f.hex_16.Thm_Kyprianou_Ch10_Grey_actual_cumulant_initial_generator
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_initial_generator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:33:48.747033+00:00
-- url     : https://prove2.me/theorems/0f16c275-f2ae-5d40-b1aa-e97a437cc3f9
-- title:
--   The actual flow has an initial generator at every nonnegative Laplace parameter
-- statement:
--   Extend the positive generator to zero through the finite right limit of the reciprocal average derivative. The short-time mean-value comparison proves the initial generator at zero as well.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_cumulant_initial_generator
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hmass : ∀ t, 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤})
    (hTime : ∀ q > 0, Continuous (fun s : ℝ => (u s.toNNReal q : ℝ)))
    (hSpace : ∀ t, Continuous (u t))
    (hStrict : ∀ t, StrictMono (u t))
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (h0 : ∀ q, u 0 q = q) :
    ∃ G : ℝ → ℝ, 0 ≤ G 0 ∧ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) ∧
      (∀ q : ℝ, 0 ≤ q → HasDerivWithinAt (fun t : ℝ => (u t.toNNReal q.toNNReal : ℝ))
        (G q) (Ici 0) 0) ∧
      (∀ q : ℝ, 0 < q → ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s : ℝ => (u s.toNNReal q.toNNReal : ℝ))
        (G (u t.toNNReal q.toNNReal : ℝ)) (Ici 0) t) := by sorry
