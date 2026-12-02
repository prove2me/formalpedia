-- Prove2me | solution 1 for DeGiorgi.harnack_on_ball_ae_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:35.269616+00:00
-- url     : https://prove2.me/submissions/649ed762-0fc7-43d3-942d-2245b954b31b

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_3b.hex_cc.Thm_DeGiorgi_harnack_on_ball
import Theorems.hex_4a.hex_3b.Thm_DeGiorgi_positiveBallRepresentative_ae_eq
import Theorems.hex_63.hex_0a.Thm_DeGiorgi_positiveBallRepresentative_pos
import Theorems.hex_3a.hex_6f.Thm_DeGiorgi_IsSolution_congr_ae
import Theorems.hex_d6.hex_c3.Thm_DeGiorgi_IsSubsolution_congr_ae
import Theorems.hex_07.hex_31.Thm_DeGiorgi_IsSupersolution_congr_ae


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
    (hd : 2 < (d : ℝ))
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (A : NormalizedEllipticCoeff d (Metric.ball x₀ R))
    {u : E → ℝ}
    (hu_pos : ∀ᵐ x ∂ ballMeasure x₀ R, 0 < u x)
    (hsol : IsSolution A.1 u) :
    essSup u (ballMeasure x₀ (R / 2 : ℝ)) ≤
      Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u (ballMeasure x₀ (R / 2 : ℝ)) := by
  let v : E → ℝ := positiveBallRepresentative u x₀ R 1
  have hv_ae_ball : v =ᵐ[ballMeasure x₀ R] u :=
    positiveBallRepresentative_ae_eq (x₀ := x₀) (R := R) (δ := 1) hu_pos
  have hv_pos : ∀ x ∈ Metric.ball x₀ R, 0 < v x :=
    positiveBallRepresentative_pos (x₀ := x₀) (R := R) (δ := 1) zero_lt_one
  have hv_sol : IsSolution A.1 v := hsol.congr_ae hv_ae_ball.symm
  have hhalf_sub : Metric.ball x₀ (R / 2 : ℝ) ⊆ Metric.ball x₀ R := by
    exact Metric.ball_subset_ball (by linarith)
  have hv_ae_half : v =ᵐ[ballMeasure x₀ (R / 2 : ℝ)] u :=
    ae_restrict_of_ae_restrict_of_subset hhalf_sub hv_ae_ball
  have hbase := harnack_on_ball (d := d) hd hR A hv_pos hv_sol
  rw [essSup_congr_ae hv_ae_half, essInf_congr_ae hv_ae_half] at hbase
  exact hbase
end DeGiorgi
