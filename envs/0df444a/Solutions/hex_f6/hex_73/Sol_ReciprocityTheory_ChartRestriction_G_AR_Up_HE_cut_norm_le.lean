-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.cut_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:19:58.382329+00:00
-- url     : https://prove2.me/submissions/17974e5f-2242-4cbc-8b55-c85039f1e3f5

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
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (y : V n) : ‖cut ε hε y‖ ≤ 1 := by
  unfold cut
  have h0 : 0 ≤ (bumpE ε hε : V n → ℝ) y := (bumpE ε hε).nonneg
  have h1 : (bumpE ε hε : V n → ℝ) y ≤ 1 := (bumpE ε hε).le_one
  first
  | (rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  | (rw [Complex.norm_of_nonneg h0]; exact h1)
  | simpa [abs_of_nonneg h0] using h1
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
