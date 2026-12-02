-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.dist_sphereOneRadial_le_of_mem_badAnnulusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:34.121777+00:00
-- url     : https://prove2.me/submissions/45e84735-6ab5-42ea-90cd-3121c7e71fe7

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution {ε : ℝ} {x : E}
    (_hε : 0 ≤ ε) (hε' : ε < 1) (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    dist x (sphereOneRadial x) ≤ ε := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε']
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by
    simp [sub_eq_add_neg, add_smul, one_smul]
  calc
    dist x (sphereOneRadial x) = |‖x‖ - 1| := by
      rw [dist_eq_norm, sphereOneRadial, hsub, norm_smul, Real.norm_eq_abs]
      have hmul : (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 := by
        field_simp [hx0]
      calc
        |1 - ‖x‖⁻¹| * ‖x‖ = |1 - ‖x‖⁻¹| * |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg _)]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [← abs_mul]
        _ = |‖x‖ - 1| := by rw [hmul]
    _ ≤ ε := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hx.1, hx.2]
end DeGiorgi.SmoothApproximationInternal
