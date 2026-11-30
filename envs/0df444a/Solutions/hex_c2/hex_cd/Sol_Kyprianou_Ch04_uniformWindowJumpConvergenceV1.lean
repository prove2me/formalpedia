-- Prove2me | solution 1 for Kyprianou.Ch04.uniformWindowJumpConvergenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:34:10.982863+00:00
-- url     : https://prove2.me/submissions/ecaba27c-b60b-447e-979a-ba19fb61459f

import Mathlib
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false
/-- Uniform convergence on a finite horizon passes to the jump at every positive time. -/
theorem solution (U : ℕ → NNReal → ℝ) (f : NNReal → ℝ) (T t : NNReal)
    (ht : 0 < t) (htT : t ≤ T) (l : ℕ → ℝ) (v : ℝ)
    (hU : ∀ n, Tendsto (U n) (nhdsWithin t (Iio t)) (nhds (l n)))
    (hf : Tendsto f (nhdsWithin t (Iio t)) (nhds v))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, |U n s - f s| < δ) :
    Tendsto (fun n => U n t - l n) atTop (nhds (f t - v)) := by
  haveI : NeBot (nhdsWithin t (Iio t)) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hleft : Tendsto l atTop (nhds v) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N,hN⟩ := hu (δ/2) (by linarith)
    refine ⟨N,fun n hn => ?_⟩
    have hle : |l n - v| ≤ δ/2 := by
      apply le_of_tendsto ((hU n).sub hf).abs
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
      exact (hN n hn s (hs.le.trans htT)).le
    rw [Real.dist_eq]
    linarith
  have hright : Tendsto (fun n => U n t) atTop (nhds (f t)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N,hN⟩ := hu δ hδ
    exact ⟨N,fun n hn => by simpa [Real.dist_eq] using hN n hn t htT⟩
  exact hright.sub hleft
