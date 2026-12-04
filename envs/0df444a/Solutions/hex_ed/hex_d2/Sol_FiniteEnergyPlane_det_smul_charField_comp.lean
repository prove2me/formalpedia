-- Prove2me | solution 1 for FiniteEnergyPlane.det_smul_charField_comp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T21:36:31.280192+00:00
-- url     : https://prove2.me/submissions/12f7b0a5-0b0d-49de-803c-e7b0d5f18f01

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



set_option autoImplicit false

namespace FiniteEnergyPlane

open scoped ContDiff

theorem det_smul_charField_comp_aux (e : ℂ → V 1) (φ : ℂ → ℂ) (ζ : ℂ)
    (he : DifferentiableAt ℝ e (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • charField e (φ ζ) =
      fderiv ℝ φ ζ (charField (fun ζ => e (φ ζ)) ζ) := by
  set A := fderiv ℝ φ ζ with hA
  set D := fderiv ℝ e (φ ζ) with hD
  have hcomp : fderiv ℝ (fun ζ => e (φ ζ)) ζ = D.comp A := fderiv_comp ζ he hφ
  set x := e (φ ζ) with hx
  have hdet : (A : ℂ →ₗ[ℝ] ℂ).det = (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    ring
  have hlin : ∀ (u v : V 1) (a b : ℝ),
      liouville x (a • u + b • v) = a * liouville x u + b * liouville x v := by
    intro u v a b
    have key : ∀ v : V 1, liouville x v = ∑ k, (j0 x k / 2) * v k := by
      intro v
      simp only [liouville, omega0, dot, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [key, key, key]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdec : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w => by
    apply Complex.ext <;> simp
  have hα : ∀ w : ℂ, liouville x (D w) =
      w.re * liouville x (D 1) + w.im * liouville x (D Complex.I) := by
    intro w
    conv_lhs => rw [hdec w, map_add, map_smul, map_smul]
    exact hlin _ _ _ _
  have hAw : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := by
    intro w
    conv_lhs => rw [hdec w, map_add, map_smul, map_smul]
  have hL : charField (fun ζ => e (φ ζ)) ζ =
      ⟨liouville x (D (A Complex.I)), -liouville x (D (A 1))⟩ := by
    simp only [charField, ds, dt, hcomp, ContinuousLinearMap.comp_apply, hx]
  have hR : charField e (φ ζ) = ⟨liouville x (D Complex.I), -liouville x (D 1)⟩ := rfl
  rw [hL, hR, hAw, hdet, hα (A Complex.I), hα (A 1)]
  apply Complex.ext <;> simp <;> ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (e : ℂ → V 1) (φ : ℂ → ℂ) (ζ : ℂ)
    (he : DifferentiableAt ℝ e (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • charField e (φ ζ) =
      fderiv ℝ φ ζ (charField (fun ζ => e (φ ζ)) ζ) :=
  det_smul_charField_comp_aux e φ ζ he hφ
