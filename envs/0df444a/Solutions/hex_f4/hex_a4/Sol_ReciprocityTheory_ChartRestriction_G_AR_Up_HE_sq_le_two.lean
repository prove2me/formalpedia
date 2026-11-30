-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.sq_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:17:38.139057+00:00
-- url     : https://prove2.me/submissions/d13ef6b6-0875-43a4-8d0c-1479b04fc1c9

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (a b : ℂ) : ‖b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have h1 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    calc ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
  have h0 : 0 ≤ ‖b‖ := norm_nonneg _
  have h2 : ‖b‖ ^ 2 ≤ (‖a‖ + ‖a - b‖) ^ 2 := by
    have := mul_le_mul h1 h1 h0 (by positivity)
    nlinarith [this]
  nlinarith [h2, sq_nonneg (‖a‖ - ‖a - b‖)]
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
