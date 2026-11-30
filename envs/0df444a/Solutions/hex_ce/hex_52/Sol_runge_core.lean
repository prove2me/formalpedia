-- Prove2me | solution 1 for runge_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:57.190801+00:00
-- url     : https://prove2.me/submissions/0a0a018c-e58e-4e00-9274-493603a2b1c8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_84.hex_f6.Thm_helmholtz_eq_zero_of_isPreconnected
public import Theorems.hex_8d.hex_af.Thm_helmholtz_exterior_eq_zero
public import Theorems.hex_11.hex_ed.Thm_integral_helmholtz_green
public import Theorems.hex_6a.hex_3c.Thm_exists_helmholtz_potential

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {Ω A : Set ℂ} (hΩ : IsOpen Ω) (hA : IsCompact A)
    (hAΩ : A ⊆ Ω) (hAc : IsPreconnected Aᶜ) {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGA : ∀ z ∉ A, G z = 0) (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → 𝓕 G ξ = 0) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ Ω) : ∫ z, G z * φ z = 0 := by
  have hGc : HasCompactSupport G :=
    HasCompactSupport.intro hA fun z hz => hGA z hz
  obtain ⟨w, hw, hwe, hw2, hdw2⟩ := exists_helmholtz_potential hk hG hGc hvan
  obtain ⟨R0, hR0⟩ := hA.isBounded.subset_closedBall 0
  have hAo : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  have hwH : IsHelmholtzOn k w Aᶜ := by
    refine ⟨hw.contDiffOn, fun z hz => ?_⟩
    rw [hwe z, hGA z hz, neg_zero]
  have hext : {z : ℂ | R0 < ‖z‖} ⊆ Aᶜ := fun z hz hzA => by
    have := hR0 hzA
    simp only [mem_closedBall, dist_zero_right] at this
    exact absurd hz (not_lt.2 this)
  have hwext := helmholtz_exterior_eq_zero hk (hwH.mono hext) hw2 hdw2
  have hwA : ∀ z ∉ A, w z = 0 :=
    helmholtz_eq_zero_of_isPreconnected hk.ne' hAo hAc hwH
      (isOpen_lt continuous_const continuous_norm)
      ⟨((|R0| + 1 : ℝ) : ℂ), by
        simp only [mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]; linarith [le_abs_self R0]⟩
      hext (fun z hz => hwext z hz)
  have hgr := integral_helmholtz_green hΩ hA hAΩ hw hwA hφ
  simp only [hwe, neg_mul, integral_neg, neg_eq_zero] at hgr
  exact hgr
