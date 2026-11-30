-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.norm_coord_le_of_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:59.646551+00:00
-- url     : https://prove2.me/submissions/ca88fb32-5ae9-475a-9bc3-d3918f6298cb

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution {R : ℝ} (hR : R ≤ 2) {x : Fin D → ℂ} (hx : x ∈ ball (0 : Fin D → ℂ) R)
    (i : Fin D) : ‖x i‖ ≤ 2 :=
  (norm_le_pi_norm x i).trans ((mem_ball_zero_iff.1 hx).le.trans hR)
end ReciprocityTheory.AnForm.P.RegularChartScaling
