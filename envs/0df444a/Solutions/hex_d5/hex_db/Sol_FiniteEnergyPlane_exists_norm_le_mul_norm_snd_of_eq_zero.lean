-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_le_mul_norm_snd_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:23:02.230945+00:00
-- url     : https://prove2.me/submissions/88d68806-1cef-4f87-be53-0baf05f174df

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `C¹` map on an open subset of a product `E × F` that vanishes on `E × {0}` is bounded near a
point `(x₀, 0)` by a multiple of the norm of the second coordinate. -/
theorem exists_norm_le_mul_norm_snd_of_eq_zero_aux {E F X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : E × F → X) (U : Set (E × F)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h0 : ∀ x : E, (x, (0 : F)) ∈ U → f (x, 0) = 0) (x₀ : E) (hx₀ : (x₀, (0 : F)) ∈ U) :
    ∃ r > 0, ∃ M : ℝ, ∀ q ∈ ball (x₀, (0 : F)) r, ‖f q‖ ≤ M * ‖q.2‖ := by
  set q₀ : E × F := (x₀, 0)
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hca : ContinuousAt (fderiv ℝ f) q₀ := hcont.continuousAt (hU.mem_nhds hx₀)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU q₀ hx₀
  obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.continuousAt_iff.1 hca 1 one_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ‖fderiv ℝ f q₀‖ + 1, ?_⟩
  intro q hq
  set B := ball q₀ (min r₁ r₂)
  have hBU : B ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hr₁U
  have hdiff : ∀ y ∈ B, DifferentiableAt ℝ f y := fun y hy =>
    ((hf.contDiffAt (hU.mem_nhds (hBU hy))).differentiableAt one_ne_zero)
  have hbound : ∀ y ∈ B, ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f q₀‖ + 1 := by
    intro y hy
    have hy2 : dist y q₀ < r₂ := lt_of_lt_of_le hy (min_le_right _ _)
    have := hr₂b hy2
    rw [dist_eq_norm] at this
    have h3 := norm_le_insert' (fderiv ℝ f y) (fderiv ℝ f q₀)
    linarith
  have hq' : (q.1, (0 : F)) ∈ B := by
    have hq1 : dist q q₀ < min r₁ r₂ := hq
    show dist (q.1, (0 : F)) q₀ < min r₁ r₂
    have h1 : dist (q.1, (0 : F)) q₀ = dist q.1 x₀ := by
      rw [Prod.dist_eq]; simp [q₀]
    have h2 : dist q.1 x₀ ≤ dist q q₀ := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_ball _ _) hq' hq
  rw [h0 q.1 (hBU hq'), sub_zero] at hmv
  have hn : ‖q - (q.1, (0 : F))‖ = ‖q.2‖ := by
    rw [Prod.norm_def]; simp
  rwa [hn] at hmv

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : E × F → X) (U : Set (E × F)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h0 : ∀ x : E, (x, (0 : F)) ∈ U → f (x, 0) = 0) (x₀ : E) (hx₀ : (x₀, (0 : F)) ∈ U) :
    ∃ r > 0, ∃ M : ℝ, ∀ q ∈ ball (x₀, (0 : F)) r, ‖f q‖ ≤ M * ‖q.2‖ :=
  exists_norm_le_mul_norm_snd_of_eq_zero_aux f U hU hf h0 x₀ hx₀
