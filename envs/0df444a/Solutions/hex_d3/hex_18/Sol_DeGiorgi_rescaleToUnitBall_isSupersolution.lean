-- Prove2me | solution 1 for DeGiorgi.rescaleToUnitBall_isSupersolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:09:00.200166+00:00
-- url     : https://prove2.me/submissions/df46b261-791e-4ee2-9554-fad87e0ac7dd

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_40.hex_79.Thm_DeGiorgi_bilinFormOfCoeff_eq_left
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
attribute [simp] rescaleToUnitBall_transportFromUnitBall
private lemma bilinForm_rescaleToUnitBall
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u φ : E → ℝ}
    (hu : MemW1pWitness 2 u (Metric.ball x₀ R))
    (hφ : MemW1pWitness 2 φ (Metric.ball (0 : E) 1)) :
    bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A)
      (hu.rescale_to_unitBall (d := d) (x₀ := x₀) (R := R) hR) hφ =
      ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
        bilinFormOfCoeff A hu
          (hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR) := by
  let huR := hu.rescale_to_unitBall (d := d) (x₀ := x₀) (R := R) hR
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hpoint :
      ∀ z : E,
        bilinFormIntegrandOfCoeff
            (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z =
          R ^ (2 : ℕ) *
            bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
    intro z
    have hmat :
        matMulE (A.a (x₀ + R • z)) (R • hu.weakGrad (x₀ + R • z)) =
          R • matMulE (A.a (x₀ + R • z)) (hu.weakGrad (x₀ + R • z)) := by
      ext i
      simp [matMulE_apply, Matrix.mulVec_smul, Pi.smul_apply]
    have hgrad :
        hφ.weakGrad z = R • hφB.weakGrad (x₀ + R • z) := by
      ext i
      simp [hφB, MemW1pWitness.transportFromUnitBall, smul_eq_mul, sub_eq_add_neg,
        smul_smul, inv_mul_cancel₀ hR.ne']
      rw [mul_inv_cancel₀ hR.ne', one_mul]
    calc
      bilinFormIntegrandOfCoeff
          (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z
          = ⟪matMulE (A.a (x₀ + R • z)) (R • hu.weakGrad (x₀ + R • z)),
              hφ.weakGrad z⟫_ℝ := by
                simp [bilinFormIntegrandOfCoeff, huR, rescaleCoeffToUnitBall,
                  MemW1pWitness.rescale_to_unitBall]
      _ = ⟪R • matMulE (A.a (x₀ + R • z)) (hu.weakGrad (x₀ + R • z)),
            R • hφB.weakGrad (x₀ + R • z)⟫_ℝ := by rw [hmat, hgrad]
      _ = R ^ (2 : ℕ) *
            bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
            simp [bilinFormIntegrandOfCoeff, hφB, inner_smul_left, inner_smul_right,
              pow_two, mul_assoc]
  unfold bilinFormOfCoeff
  calc
    ∫ z in Metric.ball (0 : E) 1,
        bilinFormIntegrandOfCoeff
          (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ z
        = ∫ z in Metric.ball (0 : E) 1,
            R ^ (2 : ℕ) * bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
              apply integral_congr_ae
              filter_upwards with z
              exact hpoint z
    _ = R ^ (2 : ℕ) * ∫ z in Metric.ball (0 : E) 1,
          bilinFormIntegrandOfCoeff A hu hφB (x₀ + R • z) := by
            rw [integral_const_mul]
    _ = R ^ (2 : ℕ) *
          ((R ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in Metric.ball x₀ R, bilinFormIntegrandOfCoeff A hu hφB x) := by
              rw [affine_cov_helper (d := d) (x₀ := x₀) (R := R) hR
                (fun x => bilinFormIntegrandOfCoeff A hu hφB x)]
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
          ∫ x in Metric.ball x₀ R, bilinFormIntegrandOfCoeff A hu hφB x := by
            ring
    _ = ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) *
          bilinFormOfCoeff A hu hφB := by
            rfl
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
attribute [simp] rescaleToUnitBall_transportFromUnitBall
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : EllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hsuper : IsSupersolution A u) :
    IsSupersolution (rescaleCoeffToUnitBall (d := d) hR A)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
  rcases hsuper with ⟨hu_mem, hsuper_ineq⟩
  let hu : MemW1pWitness 2 u (Metric.ball x₀ R) := DeGiorgi.MemW1p.someWitness hu_mem
  let huR := hu.rescale_to_unitBall (d := d) (x₀ := x₀) (R := R) hR
  refine ⟨huR.memW1p, ?_⟩
  intro hu' φ hφ0 hφ hφ_nonneg
  let hφB := hφ.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hφB0 :
      MemH01 (DeGiorgi.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) φ)
        (Metric.ball x₀ R) :=
    MemW01p.transportFromUnitBall (d := d) (x₀ := x₀) (R := R) hR hφ0
  have hball : 0 ≤ bilinFormOfCoeff A hu hφB := by
    exact hsuper_ineq hu _ hφB0 hφB (by
      intro x
      exact hφ_nonneg (R⁻¹ • (x - x₀)))
  have hconst_nonneg : 0 ≤ ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ) : ℝ) := by
    positivity
  calc
    0 ≤ ((R ^ Module.finrank ℝ E)⁻¹ * R ^ (2 : ℕ)) * bilinFormOfCoeff A hu hφB :=
      mul_nonneg hconst_nonneg hball
    _ = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) huR hφ := by
          symm
          simpa [huR, hφB] using bilinForm_rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR A hu hφ
    _ = bilinFormOfCoeff (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR A) hu' hφ := by
          symm
          exact bilinFormOfCoeff_eq_left Metric.isOpen_ball _ hu' huR hφ
end DeGiorgi
