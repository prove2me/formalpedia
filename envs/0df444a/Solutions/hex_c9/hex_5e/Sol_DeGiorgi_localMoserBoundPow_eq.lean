-- Prove2me | solution 1 for DeGiorgi.localMoserBoundPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:16.343262+00:00
-- url     : https://prove2.me/submissions/a5262121-3e80-4f8e-91c5-c39f3ad87b2d

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) :
    (localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ^ p₀ =
      C_Moser d * (2 : ℝ) ^ (d : ℝ) *
        A.1.Λ ^ ((d : ℝ) / 2) *
        (p₀ / (p₀ - 1)) ^ (d : ℝ) *
        (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) := by
  let B : ℝ := C_Moser d * (2 : ℝ) ^ (d : ℝ)
  let L : ℝ := A.1.Λ ^ ((d : ℝ) / (2 * p₀))
  let P : ℝ := (p₀ / (p₀ - 1)) ^ ((d : ℝ) / p₀)
  let I : ℝ := ∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume
  have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    refine mul_nonneg ?_ ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
    · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact Real.rpow_nonneg A.1.Λ_nonneg _
  have hratio_nonneg : 0 ≤ p₀ / (p₀ - 1) := by
    have hden_pos : 0 < p₀ - 1 := by
      linarith
    exact div_nonneg hp₀_pos.le hden_pos.le
  have hP_nonneg : 0 ≤ P := by
    dsimp [P]
    exact Real.rpow_nonneg hratio_nonneg _
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg ?_
    intro z
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hBpow : (B ^ ((1 : ℝ) / p₀)) ^ p₀ = B := by
    rw [← Real.rpow_mul hB_nonneg]
    have hmul : ((1 : ℝ) / p₀) * p₀ = 1 := by
      field_simp [hp₀_pos.ne']
    rw [hmul, Real.rpow_one]
  have hLpow : L ^ p₀ = A.1.Λ ^ ((d : ℝ) / 2) := by
    dsimp [L]
    rw [← Real.rpow_mul A.1.Λ_nonneg]
    have hmul : ((d : ℝ) / (2 * p₀)) * p₀ = (d : ℝ) / 2 := by
      field_simp [hp₀_pos.ne']
    rw [hmul]
  have hPpow : P ^ p₀ = (p₀ / (p₀ - 1)) ^ (d : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul hratio_nonneg]
    have hmul : ((d : ℝ) / p₀) * p₀ = (d : ℝ) := by
      field_simp [hp₀_pos.ne']
    rw [hmul]
  have hIpow : (I ^ ((1 : ℝ) / p₀)) ^ p₀ = I := by
    rw [← Real.rpow_mul hI_nonneg]
    have hmul : ((1 : ℝ) / p₀) * p₀ = 1 := by
      field_simp [hp₀_pos.ne']
    rw [hmul, Real.rpow_one]
  calc
    (localMoserPrefactor (d := d) p₀ * moserHolderNorm A u p₀) ^ p₀
        = ((B ^ ((1 : ℝ) / p₀)) * ((L * P) * I ^ ((1 : ℝ) / p₀))) ^ p₀ := by
            simp [localMoserPrefactor, moserHolderNorm, B, L, P, I,
              mul_assoc, mul_left_comm, mul_comm]
    _ = (B ^ ((1 : ℝ) / p₀)) ^ p₀ * (((L * P) * I ^ ((1 : ℝ) / p₀)) ^ p₀) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hB_nonneg _)
            (mul_nonneg (mul_nonneg hL_nonneg hP_nonneg) (Real.rpow_nonneg hI_nonneg _))]
    _ = B * (((L * P) * I ^ ((1 : ℝ) / p₀)) ^ p₀) := by
          rw [hBpow]
    _ = B * ((L * P) ^ p₀ * (I ^ ((1 : ℝ) / p₀)) ^ p₀) := by
          rw [Real.mul_rpow (mul_nonneg hL_nonneg hP_nonneg) (Real.rpow_nonneg hI_nonneg _)]
    _ = B * (L ^ p₀ * P ^ p₀ * (I ^ ((1 : ℝ) / p₀)) ^ p₀) := by
          rw [Real.mul_rpow hL_nonneg hP_nonneg]
    _ = B * (A.1.Λ ^ ((d : ℝ) / 2) * (p₀ / (p₀ - 1)) ^ (d : ℝ) * I) := by
          rw [hLpow, hPpow, hIpow]
    _ = C_Moser d * (2 : ℝ) ^ (d : ℝ) *
          A.1.Λ ^ ((d : ℝ) / 2) *
          (p₀ / (p₀ - 1)) ^ (d : ℝ) *
          (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) := by
          simp [B, I, mul_assoc, mul_left_comm, mul_comm]
end DeGiorgi
