-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.wdb_cut_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:16.755123+00:00
-- url     : https://prove2.me/submissions/d0cf0eae-2bd6-42a2-b2a9-e84ced2d0eb4

import Theorems.hex_0c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_one
import Theorems.hex_71.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_cut_zero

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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (j : Fin n) {y : V n}
    (hy : ‖y‖ < ε ∨ 2 * ε < ‖y‖) : wdb n j (cut ε hε) y = 0 := by
  have key : ∀ c : ℂ, (cut ε hε =ᶠ[𝓝 y] fun _ => c) → wdb n j (cut ε hε) y = 0 := by
    intro c hc
    unfold wdb
    rw [hc.fderiv_eq]
    simp
  rcases hy with hy | hy
  · apply key 1
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact cut_one ε hε (le_of_lt hz)
  · apply key 0
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact cut_zero ε hε (le_of_lt hz)
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
