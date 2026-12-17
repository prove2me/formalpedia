-- Prove2me | solution 2 for GlobalTheory.ShFam.exists_norm_le_mul_coord
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:27:57.682694+00:00
-- url     : https://prove2.me/submissions/2f9353b1-0cf1-40db-b950-d82b60afdbbb

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_c9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam
theorem _root_.solution {n : ℕ} {G : (Fin n → ℂ) → ℂ} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hG : DifferentiableOn ℂ G W) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ W) (k : Fin n)
    (hv : ∀ z ∈ W, z k = 0 → G z = 0) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 z₀, ‖G z‖ ≤ L * ‖z k‖ := by
  have hcont : ContinuousAt G z₀ := hG.continuousOn.continuousAt (hW.mem_nhds hz₀)
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  obtain ⟨δ₂, hδ₂, hδ₂G⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  set δ := min δ₁ δ₂ with hδdef
  set M := ‖G z₀‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  have hbd : ∀ z, dist z z₀ < δ → z ∈ W ∧ ‖G z‖ ≤ M := by
    intro z hz
    refine ⟨hδ₁W (lt_of_lt_of_le hz (min_le_left _ _)), ?_⟩
    have h1 := hδ₂G (lt_of_lt_of_le hz (min_le_right _ _))
    rw [dist_eq_norm] at h1
    have h2 : ‖G z‖ ≤ ‖G z₀‖ + ‖G z - G z₀‖ := by
      calc ‖G z‖ = ‖G z₀ + (G z - G z₀)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  by_cases hk : z₀ k = 0
  · refine ⟨M / (δ / 2), by positivity, ?_⟩
    have hball : Metric.ball z₀ (δ / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with z hz
    rw [Metric.mem_ball] at hz
    have hupd : ∀ w : ℂ, ‖w‖ < δ / 2 → dist (Function.update z k w) z₀ < δ := by
      intro w hw
      rw [dist_pi_lt_iff hδ]
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [Function.update_self, hk, dist_zero_right]
        linarith
      · rw [Function.update_of_ne hj]
        exact lt_of_le_of_lt (dist_le_pi_dist z z₀ j) (by linarith)
    have hd : DifferentiableOn ℂ (fun w => G (Function.update z k w)) (Metric.ball 0 (δ / 2)) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hmem : Function.update z k w ∈ W := (hbd _ (hupd w hw)).1
      exact (((hG _ hmem).differentiableAt (hW.mem_nhds hmem)).comp w
        (hasFDerivAt_update (𝕜 := ℂ) z w).differentiableAt).differentiableWithinAt
    have h0 : (fun w => G (Function.update z k w)) 0 = 0 :=
      hv _ (hbd _ (hupd 0 (by simp; positivity))).1 (by simp)
    have hmaps : Set.MapsTo (fun w => G (Function.update z k w)) (Metric.ball 0 (δ / 2))
        (Metric.closedBall ((fun w => G (Function.update z k w)) 0) M) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [h0, Metric.mem_closedBall, dist_zero_right]
      exact (hbd _ (hupd w hw)).2
    have hzk : z k ∈ Metric.ball (0 : ℂ) (δ / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have := dist_le_pi_dist z z₀ k
      rw [hk, dist_zero_right] at this
      linarith
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hzk
    have h0' : G (Function.update z k 0) = 0 := h0
    rw [h0', dist_zero_right, dist_zero_right] at this
    simpa [Function.update_eq_self] using this
  · have hk' : 0 < ‖z₀ k‖ := norm_pos_iff.mpr hk
    refine ⟨2 * M / ‖z₀ k‖, by positivity, ?_⟩
    have hball : Metric.ball z₀ (min δ (‖z₀ k‖ / 2)) ∈ 𝓝 z₀ := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with z hz
    rw [Metric.mem_ball, lt_min_iff] at hz
    have h1 := (hbd z hz.1).2
    have h2 : ‖z₀ k‖ / 2 ≤ ‖z k‖ := by
      have h3 := dist_le_pi_dist z z₀ k
      rw [dist_eq_norm] at h3
      have h4 := norm_sub_norm_le (z₀ k) (z k)
      have h5 : ‖z₀ k - z k‖ = ‖z k - z₀ k‖ := norm_sub_rev _ _
      linarith [hz.2]
    calc ‖G z‖ ≤ M := h1
      _ = 2 * M / ‖z₀ k‖ * (‖z₀ k‖ / 2) := by field_simp
      _ ≤ 2 * M / ‖z₀ k‖ * ‖z k‖ := by gcongr
