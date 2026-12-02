-- Prove2me | solution 1 for DeGiorgi.deGiorgi_exact_height_threshold_on_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T19:35:19.009411+00:00
-- url     : https://prove2.me/submissions/c1a3ec05-f534-4408-b799-726aa2d869b7

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
import Theorems.hex_3d.hex_fe.Thm_DeGiorgi_C_DeGiorgiSmallness_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hI₀_pos :
      0 < ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) :
    0 < C_DeGiorgiSmallness d K *
      Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  exact mul_pos
    (C_DeGiorgiSmallness_pos (d := d) hK)
    (Real.sqrt_pos.2 hI₀_pos)
end DeGiorgi
