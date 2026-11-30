-- Prove2me | solution 1 for GlobalTheory.differentiableOn_integral_of_bounded_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:58.635987+00:00
-- url     : https://prove2.me/submissions/799fe0ea-9407-4f9d-8b68-dfd9aa868430

import Mathlib
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Type} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (F : ℂ → X → ℂ) (s₀ : ℂ) (r M : ℝ)
    (hmeas : ∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (F s) ρ)
    (hdiff : ∀ x, DifferentiableOn ℂ (fun s => F s x) (Metric.ball s₀ r))
    (hbd : ∀ s ∈ Metric.ball s₀ r, ∀ x, ‖F s x‖ ≤ M) :
    DifferentiableOn ℂ (fun s => ∫ x, F s x ∂ρ) (Metric.ball s₀ r) := by
  intro s₁ hs₁
  have hs₁' : dist s₁ s₀ < r := hs₁
  set ε : ℝ := (r - dist s₁ s₀) / 2 with hε
  have εpos : 0 < ε := by rw [hε]; linarith
  have hsub : ∀ y ∈ Metric.ball s₁ ε, Metric.closedBall y ε ⊆ Metric.ball s₀ r := by
    intro y hy z hz
    rw [Metric.mem_ball] at hy ⊢
    rw [Metric.mem_closedBall] at hz
    calc dist z s₀ ≤ dist z y + dist y s₁ + dist s₁ s₀ := by
          linarith [dist_triangle z y s₀, dist_triangle y s₁ s₀]
      _ < r := by linarith
  have hball : Metric.ball s₁ ε ⊆ Metric.ball s₀ r := fun y hy =>
    hsub y hy (Metric.mem_closedBall_self εpos.le)
  have hDA : ∀ x, ∀ y ∈ Metric.ball s₀ r,
      HasDerivAt (fun s => F s x) (deriv (fun s => F s x) y) y :=
    fun x y hy => ((hdiff x).differentiableAt (Metric.isOpen_ball.mem_nhds hy)).hasDerivAt
  have hbound : ∀ x, ∀ y ∈ Metric.ball s₁ ε, ‖deriv (fun s => F s x) y‖ ≤ M / ε := by
    intro x y hy
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le εpos
    · exact (hdiff x).diffContOnCl_ball (hsub y hy)
    · intro z hz
      exact hbd z (hsub y hy (Metric.sphere_subset_closedBall hz)) x
  have hF'meas : AEStronglyMeasurable (fun x => deriv (fun s => F s x) s₁) ρ := by
    let h : ℕ → ℂ := fun n => ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hpos : ∀ n : ℕ, 0 < ε / ((n : ℝ) + 2) := fun n => by positivity
    have hmem : ∀ n, s₁ + h n ∈ Metric.ball s₀ r := by
      intro n
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [h, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (hpos n), div_lt_iff₀ (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have htend : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        exact h2
      · simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, h]
        exact Complex.ofReal_ne_zero.2 (hpos n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (h n)⁻¹ • (F (s₁ + h n) x - F s₁ x)) (fun n => ?_) ?_
    · exact ((hmeas _ (hmem n)).sub (hmeas _ hs₁)).const_smul (h n)⁻¹
    · exact ae_of_all _ fun x =>
        (hasDerivAt_iff_tendsto_slope_zero.1 (hDA x s₁ hs₁)).comp htend
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (F := F)
    (F' := fun y x => deriv (fun s => F s x) y) (x₀ := s₁) (bound := fun _ => M / ε)
    (Metric.ball_mem_nhds s₁ εpos)
    (Eventually.mono (Metric.isOpen_ball.mem_nhds hs₁) (fun y hy => hmeas y hy))
    (Integrable.of_bound (hmeas s₁ hs₁) M (ae_of_all _ fun x => hbd s₁ hs₁ x))
    hF'meas
    (ae_of_all _ fun x y hy => hbound x y hy)
    (integrable_const _)
    (ae_of_all _ fun x y hy => hDA x y (hball hy))
  exact key.2.differentiableAt.differentiableWithinAt
end GlobalTheory
