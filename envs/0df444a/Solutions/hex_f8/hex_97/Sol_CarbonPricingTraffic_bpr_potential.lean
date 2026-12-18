-- Prove2me | solution 1 for CarbonPricingTraffic.bpr_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:10.989796+00:00
-- url     : https://prove2.me/submissions/3de90c17-ec80-4069-aed1-52964e0ed89e

import Mathlib

theorem solution (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    MonotoneOn (fun x : ℝ => α * (1 + β * (x / γ) ^ 4)) (Set.Ici 0) ∧
    (∀ x : ℝ, ∫ t in (0 : ℝ)..x, α * (1 + β * (t / γ) ^ 4) = α * (x + β * x ^ 5 / (5 * γ ^ 4))) ∧
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => α * (x + β * x ^ 5 / (5 * γ ^ 4))) := by
  have hγ4 : 0 < γ ^ 4 := by positivity
  have hmono : MonotoneOn (fun x : ℝ => α * (1 + β * (x / γ) ^ 4)) (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    have h1 : (a / γ) ^ 4 ≤ (b / γ) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg ha hγ.le) (div_le_div_of_nonneg_right hab hγ.le) 4
    have h2 : β * (a / γ) ^ 4 ≤ β * (b / γ) ^ 4 := mul_le_mul_of_nonneg_left h1 hβ
    exact mul_le_mul_of_nonneg_left (by linarith) hα
  refine ⟨hmono, fun x => ?_, ?_⟩
  · have e : (fun t : ℝ => α * (1 + β * (t / γ) ^ 4)) =
        fun t => α + (α * β / γ ^ 4) * t ^ 4 := by
      funext t; field_simp
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; field_simp; ring
    · exact continuous_const.intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  · -- derivative is the monotone BPR function, so the potential is convex
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => α * (x + β * x ^ 5 / (5 * γ ^ 4)))
        (α * (1 + β * (x / γ) ^ 4)) x := by
      intro x
      have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      have := ((hasDerivAt_id x).add ((h5.const_mul β).div_const (5 * γ ^ 4))).const_mul α
      refine this.congr_deriv ?_
      field_simp
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun x => (hderiv x).continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · have hd : deriv (fun x : ℝ => α * (x + β * x ^ 5 / (5 * γ ^ 4))) =
          fun x => α * (1 + β * (x / γ) ^ 4) := funext fun x => (hderiv x).deriv
      rw [hd]
      exact hmono.mono interior_subset
