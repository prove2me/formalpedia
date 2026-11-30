-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf.bF_diffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:20.854059+00:00
-- url     : https://prove2.me/submissions/553c5083-9831-4221-a66d-89a92eadc463

import Definitions.hex_96.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfB
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Theorems.hex_cb.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_bF_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
  Metric
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x0 : Frame X.Ψ r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
theorem _root_.solution : DifferentiableOn ℂ (bF X x0) (cellL X x0) := by
  rw [differentiableOn_pi]
  intro τ
  rw [differentiableOn_pi]
  intro a
  rw [differentiableOn_pi]
  intro c
  exact bF_diff τ a c
end ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
