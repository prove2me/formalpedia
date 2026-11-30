-- Prove2me | solution 1 for surjOn_of_extremal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:03.889476+00:00
-- url     : https://prove2.me/submissions/1bea0e92-d2a7-40dc-a831-b5f120419382

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_02.hex_14.Thm_norm_mob_lt_one
public import Theorems.hex_78.hex_33.Thm_mob_mem_ball
public import Theorems.hex_51.hex_15.Thm_mob_neg_mob
public import Theorems.hex_eb.hex_f9.Thm_mob_injOn
public import Theorems.hex_93.hex_c0.Thm_differentiableAt_mob
public import Theorems.hex_5d.hex_d7.Thm_mob_eq_zero_iff
public import Theorems.hex_d3.hex_0c.Thm_exists_sqrt_of_simplyConnected
public import Theorems.hex_ab.hex_95.Thm_hasDerivAt_psi
public import Theorems.hex_fd.hex_f6.Thm_norm_psi_deriv_lt_one

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω] {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) {f : ℂ → ℂ} (hf : Admissible Ω z₀ f)
    (hmax : ∀ g, Admissible Ω z₀ g → ‖deriv g z₀‖ ≤ ‖deriv f z₀‖) :
    SurjOn f Ω (ball 0 1) := by
  intro w hw
  by_contra hnot
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  obtain ⟨hfd, hfinj, hfmaps, hfz₀⟩ := hf
  have hfn : ∀ z ∈ Ω, ‖f z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hfmaps hz)
  -- `h = mob w ∘ f` does not vanish
  set h : ℂ → ℂ := fun z => mob w (f z) with hh
  have hhd : DifferentiableOn ℂ h Ω := fun z hz =>
    (differentiableAt_mob hw1 (hfn z hz)).comp_differentiableWithinAt z (hfd z hz)
  have hh0 : ∀ z ∈ Ω, h z ≠ 0 := by
    intro z hz h0
    rw [hh, mob_eq_zero_iff hw1 (hfn z hz)] at h0
    exact hnot ⟨z, hz, h0⟩
  obtain ⟨s, hsd, hssq⟩ := exists_sqrt_of_simplyConnected hΩ hhd hh0
  have hsn : ∀ z ∈ Ω, ‖s z‖ < 1 := by
    intro z hz
    have h1 : ‖s z‖ ^ 2 < 1 := by
      rw [← norm_pow, hssq z hz]; exact norm_mob_lt_one hw1 (hfn z hz)
    nlinarith [norm_nonneg (s z)]
  have hsinj : InjOn s Ω := by
    intro z hz z' hz' hzz
    have : h z = h z' := by rw [← hssq z hz, ← hssq z' hz', hzz]
    exact hfinj hz hz' (mob_injOn hw1 (mem_ball_zero_iff.2 (hfn z hz))
      (mem_ball_zero_iff.2 (hfn z' hz')) this)
  set c := s z₀ with hc
  have hcn : ‖c‖ < 1 := hsn z₀ hz₀
  have hc2 : c ^ 2 = -w := by
    rw [hc, hssq z₀ hz₀, hh]; simp [hfz₀]
  have hwc : w = -c ^ 2 := by rw [hc2, neg_neg]
  -- the competitor `F = mob c ∘ s`
  set F : ℂ → ℂ := fun z => mob c (s z) with hF
  have hFadm : Admissible Ω z₀ F := by
    refine ⟨fun z hz => (differentiableAt_mob hcn (hsn z hz)).comp_differentiableWithinAt z
      (hsd z hz), ?_, fun z hz => mob_mem_ball (mem_ball_zero_iff.2 hcn)
      (mem_ball_zero_iff.2 (hsn z hz)), by simp [hF, hc]⟩
    intro z hz z' hz' hzz
    exact hsinj hz hz' (mob_injOn hcn (mem_ball_zero_iff.2 (hsn z hz))
      (mem_ball_zero_iff.2 (hsn z' hz')) hzz)
  -- `f = Ψ ∘ F` on `Ω`
  set Ψ : ℂ → ℂ := fun ζ => mob (-(-c ^ 2)) (mob (-c) ζ ^ 2) with hΨ
  have hfΨ : ∀ z ∈ Ω, f z = Ψ (F z) := by
    intro z hz
    simp only [hΨ, hF]
    rw [mob_neg_mob hcn (hsn z hz), hssq z hz, hh, ← hwc, mob_neg_mob hw1 (hfn z hz)]
  have hFd : HasDerivAt F (deriv F z₀) z₀ :=
    (hFadm.1.differentiableAt (hΩ.mem_nhds hz₀)).hasDerivAt
  have hΨd := hasDerivAt_psi hcn
  have hFz₀ : F z₀ = 0 := hFadm.2.2.2
  rw [← hFz₀] at hΨd
  have hcomp : HasDerivAt (Ψ ∘ F) (2 * c / (1 + (starRingEnd ℂ) c * c) * deriv F z₀) z₀ :=
    hΨd.comp z₀ hFd
  have hfeq : f =ᶠ[𝓝 z₀] Ψ ∘ F := by
    filter_upwards [hΩ.mem_nhds hz₀] with z hz using hfΨ z hz
  have hdf : deriv f z₀ = 2 * c / (1 + (starRingEnd ℂ) c * c) * deriv F z₀ := by
    rw [hfeq.deriv_eq, hcomp.deriv]
  have hfd0 : deriv f z₀ ≠ 0 := deriv_ne_zero_of_injOn hΩ hfd hfinj hz₀
  have hFd0 : deriv F z₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdf; exact hfd0 hdf
  have hlt : ‖deriv f z₀‖ < ‖deriv F z₀‖ := by
    rw [hdf, norm_mul]
    have := norm_psi_deriv_lt_one hcn
    have hpos : 0 < ‖deriv F z₀‖ := norm_pos_iff.2 hFd0
    nlinarith
  have := hmax F hFadm
  linarith
