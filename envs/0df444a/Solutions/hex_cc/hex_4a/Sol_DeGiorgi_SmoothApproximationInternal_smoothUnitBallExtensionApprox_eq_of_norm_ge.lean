-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:05.927901+00:00
-- url     : https://prove2.me/submissions/35239793-62ee-4516-ac12-9a45f4dbe241

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_22.hex_1a.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_one_of_norm_ge
import Theorems.hex_e8.hex_6b.Thm_DeGiorgi_SmoothApproximationInternal_sphereTwoBlend_eq_zero_of_norm_ge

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
theorem _root_.solution {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : 2 + ε ≤ ‖x‖) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by
  unfold smoothUnitBallExtensionApprox
  rw [sphereTwoBlend_eq_zero_of_norm_ge (d := d) hε hx]
  rw [sphereOneBlend_eq_one_of_norm_ge (d := d) hε (by linarith [hx])]
  have h2 : 2 ≤ ‖x‖ := by linarith
  unfold unitBallExtension unitBallCutoff
  rw [max_eq_right (by linarith), min_eq_right (by positivity)]
  simp
end DeGiorgi.SmoothApproximationInternal
