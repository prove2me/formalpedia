-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalShiftAverageLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:22.754268+00:00
-- url     : https://prove2.me/submissions/9fe4f91e-582a-4709-a146-2636954c952d

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false


/-- Smooth right shifts approach the actual zero-extended classical value
even at reserve zero. The same monotone sandwich gives a deterministic
envelope when the unshifted reserve is bounded only from above. -/
theorem solution
    (f : ℝ → ℝ) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0))
    (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (he : Tendsto ε atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hprob : ∀ m, IsProbabilityMeasure (μ m))
    (hz : ∀ m, ∀ᵐ s ∂μ m, s ∈ Icc (ε m) (2*ε m))
    (g : ℕ → ℝ → ℝ) (hg : ∀ m t, g m t = ∫ s, f (t+s) ∂(μ m))
    (hi : ∀ m t, Integrable (fun s => f (t+s)) (μ m)) :
    (∀ m x, f x ≤ g m (x+ε m) ∧ g m (x+ε m) ≤ f (x+3*ε m)) ∧
      ∀ x, Tendsto (fun m => g m (x+ε m)) atTop (𝓝 (f x)) := by
  have hB (m : ℕ) (x : ℝ) : f x ≤ g m (x+ε m) ∧
      g m (x+ε m) ≤ f (x+3*ε m) := by
    letI : IsProbabilityMeasure (μ m) := hprob m
    rw [hg]
    constructor
    · calc
        f x = ∫ _ : ℝ, f x ∂(μ m) := by simp
        _ ≤ _ := integral_mono_ae (integrable_const _) (hi m _) (by
          filter_upwards [hz m] with s hs
          exact hfM (by linarith [hs.1,hε m]))
    · calc
        _ ≤ ∫ _ : ℝ, f (x+3*ε m) ∂(μ m) :=
          integral_mono_ae (hi m _) (integrable_const _) (by
            filter_upwards [hz m] with s hs
            exact hfM (by linarith [hs.2]))
        _ = _ := by simp
  refine ⟨hB,?_⟩
  intro x
  have hRight : ContinuousWithinAt f (Ici x) x := by
    by_cases hx : 0 ≤ x
    · exact (hfC x hx).mono (fun y hy => hx.trans hy)
    · have hxn : x < 0 := lt_of_not_ge hx
      change Tendsto f (𝓝[Ici x] x) (𝓝 (f x))
      rw [hfz x hxn]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxn)] with t ht
      exact (hfz t ht).symm
  have hm : Tendsto (fun m => x+3*ε m) atTop (𝓝[Ici x] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall fun m => ?_⟩
    · simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul he)
    · change x ≤ x+3*ε m
      linarith [hε m]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hRight.tendsto.comp hm) (fun m => (hB m x).1) (fun m => (hB m x).2)


