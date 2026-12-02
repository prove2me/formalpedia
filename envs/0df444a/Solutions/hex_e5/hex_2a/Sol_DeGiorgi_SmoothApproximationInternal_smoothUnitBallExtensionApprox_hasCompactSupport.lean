-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:14.627826+00:00
-- url     : https://prove2.me/submissions/cd6e2709-07dc-4cca-99b6-8b0b20bd4da1

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_f4.hex_26.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_zero_of_norm_ge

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
theorem _root_.solution
    {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} :
    HasCompactSupport (smoothUnitBallExtensionApprox (d := d) ε ψ) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) (2 + ε))
    isClosed_closedBall
  intro x hx
  have hnorm : 2 + ε ≤ ‖x‖ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  exact smoothUnitBallExtensionApprox_eq_zero_of_norm_ge (d := d) hε hnorm
end DeGiorgi.SmoothApproximationInternal
