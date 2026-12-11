-- Prove2me | solution 1 for Mata2024.Bridges.minProfileApproachesAtAtomlessRaw
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:49:31.221903+00:00
-- url     : https://prove2.me/submissions/1087059f-bf1c-4311-b1b2-4ac1b8f77c1b

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false


theorem solution (f : ℝ→ℝ) (b v y : ℝ) (x : ℕ→ℝ)
    (hx : Tendsto x atTop (𝓝 b)) (hy : y ≤ b+v)
    (hC : y=b+v → ContinuousAt f y) :
    Tendsto (fun n => f (min (x n+v) y)) atTop (𝓝 (f y)) := by
  rcases hy.lt_or_eq with h | h
  · have ht : Tendsto (fun n => x n + v) atTop (𝓝 (b+v)) := hx.add_const v
    have hev : ∀ᶠ n in atTop, f y = f (min (x n + v) y) := by
      filter_upwards [ht.eventually (lt_mem_nhds h)] with n hn
      rw [min_eq_right hn.le]
    exact tendsto_const_nhds.congr' hev
  · have hc := hC h
    have ht : Tendsto (fun n => min (x n + v) y) atTop (𝓝 y) := by
      have := (hx.add_const v).min (tendsto_const_nhds (x := y))
      rwa [← h, min_self] at this
    exact hc.tendsto.comp ht
