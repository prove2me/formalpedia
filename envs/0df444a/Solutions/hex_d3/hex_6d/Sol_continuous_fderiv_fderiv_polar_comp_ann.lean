-- Prove2me | solution 1 for continuous_fderiv_fderiv_polar_comp_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:30.428585+00:00
-- url     : https://prove2.me/submissions/2176aa00-6187-463d-b35b-3c3e65384e03

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus
public import Theorems.hex_64.hex_97.Thm_ann_continuousOn_fderiv_fderiv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) {ρ : ℝ}
    (hρ : |ρ| ∈ Ioo a b) :
    Continuous fun θ : ℝ => fderiv ℝ (fderiv ℝ ψ) ((ρ : ℂ) * cexp (θ * I)) :=
  (ann_continuousOn_fderiv_fderiv hψ).comp_continuous (by fun_prop) fun θ => polar_mem_annulus θ hρ
