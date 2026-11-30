-- Prove2me | solution 1 for helmholtz_polar_ann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:29.913031+00:00
-- url     : https://prove2.me/submissions/6441bfa0-0530-4a90-902c-4fb81ac236d0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_9d.hex_13.Thm_bilin_rot_trace
public import Theorems.hex_66.hex_3d.Thm_polar_mem_annulus

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (hψ : IsHelmholtzOn k ψ (annulus a b)) {ρ : ℝ} (θ : ℝ) (hρ : |ρ| ∈ Ioo a b) :
    let z := (ρ : ℂ) * cexp (θ * I)
    let e := cexp (θ * I)
    (ρ : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ψ) z e e +
      (fderiv ℝ (fderiv ℝ ψ) z (z * I) (z * I) + fderiv ℝ ψ z (z * I * I)) +
      ρ * fderiv ℝ ψ z e + (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * ψ z = 0 := by
  intro z e
  have hz : z ∈ annulus a b := polar_mem_annulus θ hρ
  have hH := hψ.2 z hz
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at hH
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hH
  have hrot := bilin_rot_trace (fderiv ℝ (fderiv ℝ ψ) z) e (Complex.norm_exp_ofReal_mul_I θ)
  set B := fderiv ℝ (fderiv ℝ ψ) z
  set L := fderiv ℝ ψ z
  have hzI : z * I = (ρ : ℝ) • (e * I) := by simp [z, e, real_smul, mul_assoc]
  have hzII : z * I * I = (-ρ : ℝ) • e := by
    simp only [z, e, real_smul, mul_assoc, Complex.I_mul_I]; push_cast; ring
  rw [hzII, hzI, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.map_smul]
  simp only [real_smul]
  push_cast
  linear_combination (ρ : ℂ) ^ 2 * hH + (ρ : ℂ) ^ 2 * hrot
