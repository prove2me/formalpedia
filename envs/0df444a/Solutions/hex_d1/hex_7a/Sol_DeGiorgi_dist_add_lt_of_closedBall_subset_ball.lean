-- Prove2me | solution 1 for DeGiorgi.dist_add_lt_of_closedBall_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:34:27.428592+00:00
-- url     : https://prove2.me/submissions/9e349e1e-8138-4ce8-8b58-1e0d6765e43b

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    {x z : E} {R s : ℝ}
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x R) :
    dist z x + s < R := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let i0 : Fin d := ⟨0, hdpos⟩
  let e0 : E := EuclideanSpace.single i0 1
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0]
  by_cases hzx : z = x
  · let y : E := z + s • e0
    have hy_mem : y ∈ Metric.closedBall z s := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [show y - z = s • e0 by simp [y]]
      simp [norm_smul, he0_norm, Real.norm_of_nonneg hs.le]
    have hy_ball : y ∈ Metric.ball x R := hsub hy_mem
    subst hzx
    have hy_dist : dist y z = s := by
      rw [dist_eq_norm]
      rw [show y - z = s • e0 by simp [y], norm_smul, he0_norm,
        Real.norm_of_nonneg hs.le]
      ring
    have hy_ball' : dist y z < R := Metric.mem_ball.1 hy_ball
    simpa [hy_dist] using hy_ball'
  · let y : E := z + (s / ‖z - x‖) • (z - x)
    have hzx_norm : ‖z - x‖ ≠ 0 := by
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
    have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    have hy_mem : y ∈ Metric.closedBall z s := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [show y - z = (s / ‖z - x‖) • (z - x) by simp [y]]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hzx_pos.le)]
      have hmul : (s / ‖z - x‖) * ‖z - x‖ = s := by
        field_simp [hzx_norm]
      calc
        (s / ‖z - x‖) * ‖z - x‖ = s := hmul
        _ ≤ s := le_rfl
    have hy_ball : y ∈ Metric.ball x R := hsub hy_mem
    have hy_sub :
        y - x = (1 + s / ‖z - x‖) • (z - x) := by
      calc
        y - x = (z - x) + (s / ‖z - x‖) • (z - x) := by
          simp [y, sub_eq_add_neg]
          abel
        _ = (1 : ℝ) • (z - x) + (s / ‖z - x‖) • (z - x) := by simp
        _ = (1 + s / ‖z - x‖) • (z - x) := by rw [← add_smul]
    have hy_dist : dist y x = dist z x + s := by
      rw [dist_eq_norm]
      rw [hy_sub]
      rw [norm_smul]
      have hcoef_nonneg : 0 ≤ 1 + s / ‖z - x‖ := by
        positivity
      rw [Real.norm_of_nonneg hcoef_nonneg, dist_eq_norm]
      field_simp [hzx_norm]
    linarith [Metric.mem_ball.1 hy_ball, hy_dist]
end DeGiorgi
