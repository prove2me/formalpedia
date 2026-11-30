-- Prove2me | solution 1 for LCAntiConc.gaussian_envelope_from_mode
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T11:29:19.08+00:00
-- url     : https://prove2.me/submissions/a3f74b8c-19ed-45a3-8464-f044c6035274

import Mathlib

section


open Filter Set
open scoped Topology

namespace LCAntiConc

/-- A real density whose quadratic tilt is log-concave is bounded by a Gaussian about any
attained positive maximum. The second bound moves the Gaussian center to zero.
This is the pointwise density estimate used in the proof of Tiegel's Lemma 4.13. -/
theorem centered_gaussian_envelope (f : ℝ → ℝ) (κ t0 : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hκ : 0 ≤ κ) (hpos : 0 < f t0) (hmode : ∀ t, f t ≤ f t0)
    (hconc : ∀ x y, ∀ θ ∈ Icc (0 : ℝ) 1,
      (f x * Real.exp (κ * x^2 / 2)) ^ (1 - θ) *
        (f y * Real.exp (κ * y^2 / 2)) ^ θ ≤
      f ((1 - θ) * x + θ * y) * Real.exp (κ * ((1 - θ) * x + θ * y)^2 / 2)) :
    ∀ t, (f t ≤ f t0 * Real.exp (-(κ * (t - t0)^2 / 2))) ∧
      (f t ≤ (f t0 * Real.exp (κ * t0^2 / 2)) * Real.exp (-(κ * t^2 / 4))) := by
  intro t
  have hcenter : f t ≤ f t0 * Real.exp (-(κ * (t - t0)^2 / 2)) := by
    rcases (hf t).eq_or_lt with ht | ht
    · rw [← ht]
      positivity
    let g : ℝ → ℝ := fun x => f x * Real.exp (κ * x^2 / 2)
    have hgpos {x : ℝ} (hx : 0 < f x) : 0 < g x := mul_pos hx (Real.exp_pos _)
    have hlogg {x : ℝ} (hx : 0 < f x) : Real.log (g x) = Real.log (f x) + κ * x^2 / 2 := by
      dsimp [g]
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hchord (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
        Real.log (f t) - Real.log (f t0) + κ * (1 - θ) * (t - t0)^2 / 2 ≤ 0 := by
      let s := (1 - θ) * t0 + θ * t
      have hgs : g t0 ^ (1 - θ) * g t ^ θ ≤ g s := hconc t0 t θ ⟨hθ.le, hθ'.le⟩
      have hleft : 0 < g t0 ^ (1 - θ) * g t ^ θ :=
        mul_pos (Real.rpow_pos_of_pos (hgpos hpos) _) (Real.rpow_pos_of_pos (hgpos ht) _)
      have hs : 0 < f s := pos_of_mul_pos_left (hleft.trans_le hgs) (Real.exp_pos _).le
      have hlog := Real.log_le_log hleft hgs
      rw [Real.log_mul (Real.rpow_pos_of_pos (hgpos hpos) _).ne'
          (Real.rpow_pos_of_pos (hgpos ht) _).ne',
        Real.log_rpow (hgpos hpos), Real.log_rpow (hgpos ht),
        hlogg hpos, hlogg ht, hlogg hs] at hlog
      have hfs := Real.log_le_log hs (hmode s)
      have hdiff := sub_nonpos.mpr (hlog.trans (add_le_add_left hfs (κ * s^2 / 2)))
      have hexpand :
          (1 - θ) * (Real.log (f t0) + κ * t0^2 / 2) +
            θ * (Real.log (f t) + κ * t^2 / 2) - (Real.log (f t0) + κ * s^2 / 2) =
          θ * (Real.log (f t) - Real.log (f t0) + κ * (1 - θ) * (t - t0)^2 / 2) := by
        dsimp [s]
        ring
      rw [hexpand] at hdiff
      exact nonpos_of_mul_nonpos_right hdiff hθ
    have hcontinuous : Continuous (fun θ : ℝ =>
        Real.log (f t) - Real.log (f t0) + κ * (1 - θ) * (t - t0)^2 / 2) := by
      fun_prop
    have hlimit : Tendsto (fun θ : ℝ =>
        Real.log (f t) - Real.log (f t0) + κ * (1 - θ) * (t - t0)^2 / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (f t) - Real.log (f t0) + κ * (t - t0)^2 / 2)) := by
      simpa only [ContinuousWithinAt, sub_zero, mul_one] using
        (hcontinuous.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
    have hθpos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
    have hθlt : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    have hloglim : Real.log (f t) - Real.log (f t0) + κ * (t - t0)^2 / 2 ≤ 0 := by
      apply le_of_tendsto hlimit
      filter_upwards [hθpos, hθlt] with θ hθ hθ'
      exact hchord θ hθ hθ'
    calc
      f t = Real.exp (Real.log (f t)) := (Real.exp_log ht).symm
      _ ≤ Real.exp (Real.log (f t0) + -(κ * (t - t0)^2 / 2)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hloglim]
      _ = _ := by rw [Real.exp_add, Real.exp_log hpos]
  refine ⟨hcenter, hcenter.trans ?_⟩
  have hshift : -(κ * (t - t0)^2 / 2) ≤ κ * t0^2 / 2 + -(κ * t^2 / 4) := by
    nlinarith only [mul_nonneg hκ (sq_nonneg (t - 2*t0))]
  calc
    f t0 * Real.exp (-(κ * (t - t0)^2 / 2)) ≤
        f t0 * Real.exp (κ * t0^2 / 2 + -(κ * t^2 / 4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshift) hpos.le
    _ = _ := by rw [Real.exp_add, mul_assoc]

end LCAntiConc

end

namespace LCAntiConc

theorem _root_.solution (f : ℝ → ℝ) (κ t₀ : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hκ : 0 ≤ κ) (hpos : 0 < f t₀) (hmode : ∀ t, f t ≤ f t₀)
    (hconc : ∀ x y, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Real.rpow (f x * Real.exp (κ * x^2 / 2)) (1 - θ) *
        Real.rpow (f y * Real.exp (κ * y^2 / 2)) θ ≤
      f ((1 - θ) * x + θ * y) * Real.exp (κ * ((1 - θ) * x + θ * y)^2 / 2)) :
    ∀ t, (f t ≤ f t₀ * Real.exp (-(κ * (t - t₀)^2 / 2))) ∧
      (f t ≤ (f t₀ * Real.exp (κ * t₀^2 / 2)) * Real.exp (-(κ * t^2 / 4))) := @centered_gaussian_envelope f κ t₀ hf hκ hpos hmode hconc

end LCAntiConc
