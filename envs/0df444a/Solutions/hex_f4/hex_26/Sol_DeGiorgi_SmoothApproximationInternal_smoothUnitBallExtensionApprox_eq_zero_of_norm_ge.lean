-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_zero_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:13:50.147455+00:00
-- url     : https://prove2.me/submissions/58f888a9-c085-4a36-913b-344e73b8d5ab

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
theorem _root_.solution
    {ε : ℝ} (hε : 0 < ε) {ψ : E → ℝ} {x : E} (hx : 2 + ε ≤ ‖x‖) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = 0 := by
  unfold smoothUnitBallExtensionApprox
  have hβ1 : sphereOneBlend (d := d) ε x = 1 :=
    sphereOneBlend_eq_one_of_norm_ge (d := d) hε (by linarith)
  rw [sphereTwoBlend_eq_zero_of_norm_ge (d := d) hε hx]
  simp [hβ1]
end DeGiorgi.SmoothApproximationInternal
