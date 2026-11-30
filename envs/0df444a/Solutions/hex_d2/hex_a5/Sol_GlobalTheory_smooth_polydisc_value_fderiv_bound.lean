-- Prove2me | solution 1 for GlobalTheory.smooth_polydisc_value_fderiv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:14.445294+00:00
-- url     : https://prove2.me/submissions/0c74cbca-c410-4f0a-87e8-fe50f9ae4524

import Mathlib
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBall
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_sq_pi_norm_le_sum_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {e : ℕ} (f : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin e → ℂ) 1) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (0 : Fin e → ℂ) (1 / 2), |f z| ≤ C ∧
        ∀ w : Fin e → ℂ, (fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2 ≤
          C * ∑ k, ‖w k‖ ^ 2 := by
  intro e f hf
  have hK : IsCompact (Metric.closedBall (0 : Fin e → ℂ) (1 / 2)) := isCompact_closedBall _ _
  have hsub : Metric.closedBall (0 : Fin e → ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  have hd : ContinuousOn (fderiv ℝ f) (Metric.ball (0 : Fin e → ℂ) 1) :=
    hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_top)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hd.mono hsub)
  refine ⟨max B₀ (2 * B₁ ^ 2), le_max_of_le_right (by positivity), fun z hz => ⟨?_, fun w => ?_⟩⟩
  · have := hB₀ z hz
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hz1 := hB₁ z hz
    have key : ∀ v : Fin e → ℂ, (fderiv ℝ f z v) ^ 2 ≤ B₁ ^ 2 * ‖v‖ ^ 2 := by
      intro v
      have h1 : |fderiv ℝ f z v| ≤ B₁ * ‖v‖ := by
        have := (fderiv ℝ f z).le_opNorm v
        rw [Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_right hz1 (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      exact h2
    have hI : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have hS : 0 ≤ ∑ k, ‖w k‖ ^ 2 := Finset.sum_nonneg (fun k _ => by positivity)
    have hw := sq_pi_norm_le_sum_sq w
    calc (fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2
        ≤ B₁ ^ 2 * ‖w‖ ^ 2 + B₁ ^ 2 * ‖Complex.I • w‖ ^ 2 := add_le_add (key w) (key _)
      _ = (2 * B₁ ^ 2) * ‖w‖ ^ 2 := by rw [hI]; ring
      _ ≤ (2 * B₁ ^ 2) * ∑ k, ‖w k‖ ^ 2 := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ max B₀ (2 * B₁ ^ 2) * ∑ k, ‖w k‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hS
end GlobalTheory
