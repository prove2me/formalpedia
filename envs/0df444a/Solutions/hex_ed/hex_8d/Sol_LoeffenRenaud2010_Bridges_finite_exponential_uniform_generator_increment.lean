-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_exponential_uniform_generator_increment
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:16:13.570825+00:00
-- url     : https://prove2.me/submissions/554bbfc0-b225-4f2d-93df-fa78b5b7693b

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology BigOperators
set_option autoImplicit false

theorem solution {ι : Type*} (I : Finset ι) (c θ b : ι → ℝ)
    (hθ : ∀ i ∈ I, 0 ≤ θ i) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ≤ B,
      |∑ i ∈ I, c i * Real.exp (θ i*z) *
        (((Real.exp (b i*h)-1)/h)-b i)| ≤ ε := by
  have hg : ∀ i, Tendsto (fun h : ℝ => (Real.exp (b i*h)-1)/h - b i) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    intro i
    have hd : HasDerivAt (fun h : ℝ => Real.exp (b i*h)) (b i) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul (b i)).exp
      simpa using this
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ (fun x (hx : (0:ℝ) < x) => ne_of_gt hx))
    have : Tendsto (fun h : ℝ => (Real.exp (b i*h)-1)/h) (𝓝[>] (0:ℝ)) (𝓝 (b i)) := by
      refine hs.congr' ?_
      filter_upwards with h
      simp [slope_def_field]
    simpa using this.sub_const (b i)
  have hS : Tendsto (fun h : ℝ => ∑ i ∈ I, |c i| * Real.exp (θ i * B) *
      |(Real.exp (b i*h)-1)/h - b i|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := tendsto_finsetSum I (fun i _ => ((hg i).abs).const_mul (|c i| * Real.exp (θ i * B)))
    simpa using this
  filter_upwards [(tendsto_order.1 hS).2 ε hε] with h hh z hz
  calc _ ≤ ∑ i ∈ I, |c i * Real.exp (θ i*z) * (((Real.exp (b i*h)-1)/h)-b i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, |c i| * Real.exp (θ i * B) * |(Real.exp (b i*h)-1)/h - b i| := by
        apply Finset.sum_le_sum; intro i hi
        rw [abs_mul, abs_mul, Real.abs_exp]
        gcongr
        exact hθ i hi
    _ ≤ ε := hh.le

