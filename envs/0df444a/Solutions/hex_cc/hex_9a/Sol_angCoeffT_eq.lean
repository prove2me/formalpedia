-- Prove2me | solution 1 for angCoeffT_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:08.228909+00:00
-- url     : https://prove2.me/submissions/900af19e-41d2-4303-9397-42893606005d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_8f.hex_a5.Thm_hasDerivAt_polar_angle
public import Theorems.hex_64.hex_71.Thm_continuous_fderiv_polar_comp
public import Theorems.hex_9b.hex_82.Thm_angCoeff_eq_cf
public import Theorems.hex_4b.hex_fc.Thm_cf_deriv
public import Theorems.hex_69.hex_b5.Thm_exp_two_pi_mul_I_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}
theorem _root_.solution (hg : IsHelmholtzOn k g (ball 0 R)) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) (m : ℤ) :
    angCoeffT g m ρ = m * I / ρ * angCoeff g m ρ := by
  have habs : |ρ| < R := by rw [abs_of_pos hρ.1]; exact hρ.2
  have dF : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => g (ρ * cexp (θ * I)))
      (fderiv ℝ g (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)) θ := fun θ =>
    (hg.hasFDerivAt (polar_mem_ball θ habs)).comp_hasDerivAt θ (hasDerivAt_polar_angle ρ θ)
  have cF' : Continuous fun θ : ℝ => fderiv ℝ g (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I) :=
    (continuous_fderiv_polar_comp hg habs).clm_apply (by fun_prop)
  have hper : (fun θ : ℝ => g (ρ * cexp (θ * I))) (2 * π) =
      (fun θ : ℝ => g (ρ * cexp (θ * I))) 0 := by
    simp only; rw [exp_two_pi_mul_I_eq]
  have h := cf_deriv dF cF' hper m
  have h2 : cf (fun θ : ℝ => fderiv ℝ g (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)) m =
      ρ * angCoeffT g m ρ := by
    unfold cf angCoeffT
    have e : ∀ θ : ℝ, cexp (-(m * θ * I)) * fderiv ℝ g (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)
        = ρ * (cexp (-(m * θ * I)) * fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * I)) := by
      intro θ
      rw [show (ρ : ℂ) * cexp (θ * I) * I = (ρ : ℝ) • (cexp (θ * I) * I) by
        simp [real_smul, mul_assoc], ContinuousLinearMap.map_smul, real_smul]
      ring
    rw [intervalIntegral.integral_congr (fun θ _ => e θ), intervalIntegral.integral_const_mul]
    ring
  rw [h2, ← angCoeff_eq_cf] at h
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  field_simp
  linear_combination h
