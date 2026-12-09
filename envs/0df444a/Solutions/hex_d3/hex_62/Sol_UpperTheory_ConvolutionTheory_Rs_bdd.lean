-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Rs.bdd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:22.43042+00:00
-- url     : https://prove2.me/submissions/98fd881e-d744-4872-a8af-f9041f2ff6dd

import Mathlib
set_option autoImplicit false

theorem solution {F : ℂ → ℂ} (hF : ∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F σ) : ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ‖F σ‖ ≤ M := by
  have hc : ContinuousOn (fun σ : ℝ => ‖F σ‖) (Set.Icc 1 2) := by
    intro σ hσ
    have := (hF σ (by linarith [hσ.1])).continuousAt
    exact (this.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0 |>.imp fun _ h => h
  refine ⟨max M 1, by positivity, fun σ h1 h2 => ?_⟩
  have := hM ⟨σ, ⟨h1, h2⟩, rfl⟩
  simp [Metric.mem_closedBall] at this
  exact le_trans (by simpa using this) (le_max_left _ _)
