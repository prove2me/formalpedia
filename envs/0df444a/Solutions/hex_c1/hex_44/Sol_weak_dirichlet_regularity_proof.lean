-- Prove2me | solution 1 for weak_dirichlet_regularity_proof
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:34.276347+00:00
-- url     : https://prove2.me/submissions/91c1110f-5d40-452c-9069-0a02388fbf28

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_24.hex_a0.Thm_conformal_weak_regularity
public import Theorems.hex_80.hex_f2.Thm_image_mul_ofReal_ball
public import Theorems.hex_56.hex_aa.Thm_image_mul_ofReal_closedBall
public import Theorems.hex_0b.hex_3e.Thm_image_mul_ofReal_sphere
public import Theorems.hex_74.hex_71.Thm_exists_scaled_ball_subset

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {r : ℝ}
    (hr : 0 < r) (hDU : closedBall (0 : ℂ) r ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) {k : ℝ} (u : ℂ → ℝ) (hu : MemLp u 2 (volume.restrict (F '' ball 0 r)))
    (hw : WeakDirichletHelmholtz F r k u) :
    ∃ (V : Set ℂ) (φ : ℂ → ℝ), IsOpen V ∧ F '' closedBall 0 r ⊆ V ∧ ContDiffOn ℝ 1 φ V ∧
      ContDiffOn ℝ 2 φ (F '' ball 0 r) ∧
      (∀ z ∈ F '' ball 0 r, Laplacian.laplacian φ z + k ^ 2 * φ z = 0) ∧
      (∀ z ∈ F '' sphere 0 r, φ z = 0) ∧ u =ᵐ[volume.restrict (F '' ball 0 r)] φ := by
  obtain ⟨R0, hR0, hsub⟩ := exists_scaled_ball_subset hU hr hDU
  set G : ℂ → ℂ := fun η => F (r * η)
  have himg : ∀ A : Set ℂ, G '' A = F '' ((fun η : ℂ => (r : ℂ) * η) '' A) := fun A =>
    (image_image F _ A).symm
  have hball : G '' ball 0 1 = F '' ball 0 r := by rw [himg, image_mul_ofReal_ball hr]
  have hcl : G '' closedBall 0 1 = F '' closedBall 0 r := by
    rw [himg, image_mul_ofReal_closedBall hr]
  have hsph : G '' sphere 0 1 = F '' sphere 0 r := by rw [himg, image_mul_ofReal_sphere hr]
  have hmaps : MapsTo (fun η : ℂ => (r : ℂ) * η) (ball 0 R0) U := by
    intro η hη
    apply hsub
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hη) hr
  have hG : DifferentiableOn ℂ G (ball 0 R0) :=
    hF.comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn) hmaps
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hGinj : InjOn G (ball 0 R0) := fun a ha b hb hab =>
    mul_left_cancel₀ hr0 (hinj (hmaps ha) (hmaps hb) hab)
  -- a strongly measurable representative
  set ũ := hu.aestronglyMeasurable.mk u
  have hue : u =ᵐ[volume.restrict (F '' ball 0 r)] ũ := hu.aestronglyMeasurable.ae_eq_mk
  have hũ : MemLp ũ 2 (volume.restrict (G '' ball 0 1)) := by
    rw [hball]; exact hu.ae_eq hue
  have hwG : WeakDirichletHelmholtz G 1 k ũ := by
    intro W w hWo hWsub hws hw0
    rw [hcl] at hWsub
    rw [hsph] at hw0
    rw [hball, ← hw W w hWo hWsub hws hw0]
    refine integral_congr_ae ?_
    filter_upwards [hue] with z hz
    rw [hz]
  obtain ⟨V, φ, hVo, hVsub, h1, h2, h3, h4, h5⟩ :=
    conformal_weak_regularity hR0 hG hGinj hu.aestronglyMeasurable.stronglyMeasurable_mk hũ hwG
  rw [hball] at h2 h3 h5
  rw [hcl] at hVsub
  rw [hsph] at h4
  exact ⟨V, φ, hVo, hVsub, h1, h2, h3, h4, hue.trans h5⟩
