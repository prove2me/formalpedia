-- Prove2me | solution 1 for DeGiorgi.doubled_subball_subset_unitBall_of_closedBall_subset_eighth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:06.833039+00:00
-- url     : https://prove2.me/submissions/8367cefc-768a-4641-97f2-ebe1f9e17be9

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_d1.hex_7a.Thm_DeGiorgi_dist_add_lt_of_closedBall_subset_ball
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
    {x₀ z : E} {s : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 8 : ℝ)) :
    Metric.closedBall z (2 * s) ⊆ Metric.ball (0 : E) 1 := by
  intro y hy
  have hdist : dist z x₀ + s < 1 / 8 := dist_add_lt_of_closedBall_subset_ball hs hsub
  have hs_lt : s < 1 / 8 := by
    have hdist_nonneg : 0 ≤ dist z x₀ := by positivity
    have : s ≤ dist z x₀ + s := by nlinarith
    exact lt_of_le_of_lt this hdist
  have hx₀' : dist x₀ (0 : E) ≤ 1 / 2 := by simpa using hx₀
  have hyz : dist y z ≤ 2 * s := by simpa using hy
  rw [Metric.mem_ball]
  calc
    dist y (0 : E) ≤ dist y z + dist z x₀ + dist x₀ (0 : E) := dist_triangle4 _ _ _ _
    _ ≤ 2 * s + dist z x₀ + 1 / 2 := by linarith
    _ = s + (dist z x₀ + s) + 1 / 2 := by ring
    _ < s + 1 / 8 + 1 / 2 := by gcongr
    _ < 1 := by linarith
end DeGiorgi
