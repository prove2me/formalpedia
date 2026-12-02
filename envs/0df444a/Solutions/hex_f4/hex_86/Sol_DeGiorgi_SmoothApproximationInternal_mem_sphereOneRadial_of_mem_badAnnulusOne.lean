-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.mem_sphereOneRadial_of_mem_badAnnulusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:08.387138+00:00
-- url     : https://prove2.me/submissions/5cf64a25-746d-4be6-95a0-781f66469a2d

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
theorem _root_.solution {ε : ℝ} (hε : ε < 1) {x : E}
    (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    sphereOneRadial x ∈ Metric.sphere (0 : E) 1 := by
  have hxnorm : 0 < ‖x‖ := by linarith [hx.1, hε]
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  rw [Metric.mem_sphere, dist_zero_right, sphereOneRadial, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hx0]
end DeGiorgi.SmoothApproximationInternal
