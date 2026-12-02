-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.sphereTwoBlend_eq_zero_of_norm_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:35.78185+00:00
-- url     : https://prove2.me/submissions/d6b945d2-2795-4b5f-8a7b-e08c3f9c5f49

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore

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
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : 2 + ε ≤ ‖x‖) :
    sphereTwoBlend (d := d) ε x = 0 := by
  unfold sphereTwoBlend
  unfold myCutoff
  have hnonpos : ((2 + ε) - ‖x‖) / ((2 + ε) - (2 - ε)) ≤ 0 := by
    have hden : 0 < (2 + ε) - (2 - ε) := by linarith
    have hnum : (2 + ε) - ‖x‖ ≤ 0 := sub_nonpos.mpr hx
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  simpa using Real.smoothTransition.zero_of_nonpos hnonpos
end DeGiorgi.SmoothApproximationInternal
