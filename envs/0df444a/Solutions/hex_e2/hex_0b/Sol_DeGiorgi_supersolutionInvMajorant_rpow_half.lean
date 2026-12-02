-- Prove2me | solution 1 for DeGiorgi.supersolutionInvMajorant_rpow_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:21:06.642288+00:00
-- url     : https://prove2.me/submissions/113cae9b-6cff-4799-9965-752e588514a4

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Theorems.hex_7b.hex_42.Thm_DeGiorgi_superIterNormInv_zero
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ce.hex_82.Thm_DeGiorgi_one_le_C_weakHarnack0
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ((((C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
          (1 / p₀)) *
        superIterNormInv (d := d) (u := u) p₀ 0) ^ (p₀ / 2))
      =
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^ (1 / 2 : ℝ) := by
  let C : ℝ := C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)
  let I : ℝ := ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume
  have hp₀_ne : p₀ ≠ 0 := hp₀.ne'
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    refine mul_nonneg ?_ ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_weakHarnack0 (d := d))
    · exact Real.rpow_nonneg (by nlinarith [A.1.Λ_nonneg, sq_nonneg p₀]) _
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun x => by positivity
  have hCroot_nonneg : 0 ≤ C ^ (1 / p₀) := Real.rpow_nonneg hC_nonneg _
  have hIroot_nonneg : 0 ≤ I ^ (1 / p₀) := Real.rpow_nonneg hI_nonneg _
  have hmul : (1 / p₀) * (p₀ / 2) = (1 / 2 : ℝ) := by
    field_simp [hp₀_ne]
  rw [superIterNormInv_zero]
  calc
    ((C ^ (1 / p₀)) * I ^ (1 / p₀)) ^ (p₀ / 2)
        = (C ^ (1 / p₀)) ^ (p₀ / 2) * (I ^ (1 / p₀)) ^ (p₀ / 2) := by
            rw [Real.mul_rpow hCroot_nonneg hIroot_nonneg]
    _ = C ^ ((1 / p₀) * (p₀ / 2)) * I ^ ((1 / p₀) * (p₀ / 2)) := by
          rw [← Real.rpow_mul hC_nonneg, ← Real.rpow_mul hI_nonneg]
    _ = C ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) := by rw [hmul]
    _ = (C * I) ^ (1 / 2 : ℝ) := by
          symm
          rw [Real.mul_rpow hC_nonneg hI_nonneg]
end DeGiorgi
