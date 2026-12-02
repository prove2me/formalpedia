-- Prove2me | solution 1 for DeGiorgi.regularizedLog_smallBallAverage_step_le_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:44.205507+00:00
-- url     : https://prove2.me/submissions/4487a506-d8a6-447d-8a8a-49cef3ce25f0

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_95.hex_35.Thm_DeGiorgi_ball_subset_unitBall_of_mem_halfBall_of_le_eighth
import Theorems.hex_77.hex_dc.Thm_DeGiorgi_regularizedLog_smallBallAverage_step_le
import Theorems.hex_4b.hex_b1.Thm_DeGiorgi_regularizedLogMeasurable_ae_eq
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
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε)
    {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hxy : dist x y ≤ (1 / 48 : ℝ)) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
        ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by
  intro v
  let v0 : E → ℝ := regularizedLogFun (u := u) hε
  have hbase :
      |⨍ z in Metric.ball x (1 / 48 : ℝ), v0 z ∂volume -
          ⨍ z in Metric.ball y (1 / 48 : ℝ), v0 z ∂volume|
        ≤ (2 : ℝ) ^ (d + 1) *
            (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) :=
    regularizedLog_smallBallAverage_step_le (d := d) (A := A)
      hu_pos hsuper hε hx hy hxy
  have hsubx : Metric.ball x (1 / 48 : ℝ) ⊆ Metric.ball (0 : E) 1 :=
    ball_subset_unitBall_of_mem_halfBall_of_le_eighth hx (by norm_num)
  have hsuby : Metric.ball y (1 / 48 : ℝ) ⊆ Metric.ball (0 : E) 1 :=
    ball_subset_unitBall_of_mem_halfBall_of_le_eighth hy (by norm_num)
  have hEqx_restrict :
      v0 =ᵐ[volume.restrict (Metric.ball x (1 / 48 : ℝ))] v := by
    exact ae_mono (Measure.restrict_mono hsubx le_rfl)
      (regularizedLogMeasurable_ae_eq (d := d) (A := A) hu_pos hsuper hε)
  have hEqy_restrict :
      v0 =ᵐ[volume.restrict (Metric.ball y (1 / 48 : ℝ))] v := by
    exact ae_mono (Measure.restrict_mono hsuby le_rfl)
      (regularizedLogMeasurable_ae_eq (d := d) (A := A) hu_pos hsuper hε)
  have hEqx_ball :
      ∀ᵐ z ∂volume, z ∈ Metric.ball x (1 / 48 : ℝ) → v0 z = v z := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hEqx_restrict
    exact hEqx_restrict
  have hEqy_ball :
      ∀ᵐ z ∂volume, z ∈ Metric.ball y (1 / 48 : ℝ) → v0 z = v z := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hEqy_restrict
    exact hEqy_restrict
  have havgx :
      (⨍ z in Metric.ball x (1 / 48 : ℝ), v0 z ∂volume) =
        ⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume := by
    exact MeasureTheory.setAverage_congr_fun measurableSet_ball hEqx_ball
  have havgy :
      (⨍ z in Metric.ball y (1 / 48 : ℝ), v0 z ∂volume) =
        ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume := by
    exact MeasureTheory.setAverage_congr_fun measurableSet_ball hEqy_ball
  rw [havgx, havgy] at hbase
  simpa using hbase
end DeGiorgi
