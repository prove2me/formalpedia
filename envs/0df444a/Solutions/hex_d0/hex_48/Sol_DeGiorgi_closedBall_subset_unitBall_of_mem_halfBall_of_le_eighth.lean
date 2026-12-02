-- Prove2me | solution 1 for DeGiorgi.closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:34:18.992548+00:00
-- url     : https://prove2.me/submissions/19905e13-1f6d-4e67-b9ea-26996e47fe16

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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hR : R ≤ (1 / 8 : ℝ)) :
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1 := by
  intro x hx
  have hx₀' : dist x₀ (0 : E) ≤ 1 / 2 := by simpa using hx₀
  have hx' : dist x x₀ ≤ R := by simpa using hx
  rw [Metric.mem_ball]
  calc
    dist x (0 : E) ≤ dist x x₀ + dist x₀ (0 : E) := dist_triangle _ _ _
    _ ≤ R + 1 / 2 := by linarith
    _ ≤ 1 / 8 + 1 / 2 := by gcongr
    _ < 1 := by norm_num
end DeGiorgi
