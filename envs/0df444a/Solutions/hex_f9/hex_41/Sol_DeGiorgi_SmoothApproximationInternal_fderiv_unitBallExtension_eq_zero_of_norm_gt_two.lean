-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.fderiv_unitBallExtension_eq_zero_of_norm_gt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:31.131894+00:00
-- url     : https://prove2.me/submissions/4af64c9c-edd0-4ac2-a7c4-7510ed8619dd

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_fc.hex_87.Thm_DeGiorgi_unitBallExtension_eq_zero_of_two_le_norm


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
    {ψ : E → ℝ} {x : E} (hx : 2 < ‖x‖) :
    fderiv ℝ (unitBallExtension (d := d) ψ) x = 0 := by
  have hNhds : {y : E | 2 < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have hEq : unitBallExtension (d := d) ψ =ᶠ[𝓝 x] fun _ : E => (0 : ℝ) := by
    filter_upwards [hNhds] with y hy
    exact unitBallExtension_eq_zero_of_two_le_norm (d := d) (le_of_lt hy)
  simpa using (hEq.symm.fderiv_eq).symm
end DeGiorgi.SmoothApproximationInternal
