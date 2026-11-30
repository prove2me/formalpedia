-- Prove2me | solution 1 for hasDerivAt_fderiv_polar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:08.538453+00:00
-- url     : https://prove2.me/submissions/a9401376-eccf-406e-9eb5-c7de104c09f9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_7c.hex_3d.Thm_IsHelmholtzOn_hasFDerivAt_fderiv
public import Theorems.hex_8f.hex_a5.Thm_hasDerivAt_polar_angle
public import Theorems.hex_03.hex_92.Thm_hasDerivAt_exp_mul_const

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}
theorem _root_.solution (hg : IsHelmholtzOn k g (ball 0 R)) {ρ : ℝ} (habs : |ρ| < R)
    (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * c))
      (fderiv ℝ (fderiv ℝ g) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I) (cexp (θ * I) * c) +
        fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * I * c)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => fderiv ℝ g (ρ * cexp (θ * I)))
      (fderiv ℝ (fderiv ℝ g) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I)) θ :=
    (hg.hasFDerivAt_fderiv (polar_mem_ball θ habs)).comp_hasDerivAt θ
      (hasDerivAt_polar_angle ρ θ)
  exact h1.clm_apply (hasDerivAt_exp_mul_const c θ)
