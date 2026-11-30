-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:50:51.34488+00:00
-- url     : https://prove2.me/submissions/23de5c15-6e15-4e7f-b1e5-c4bfff356942

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Theorems.hex_f3.hex_7b.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_exists_far_point
import Theorems.hex_5a.hex_33.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_not_mem_coordDiv_of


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
variable {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {R C₅ : ℝ}
namespace ReciprocityTheory.AnForm.P.RegularChartScaling
theorem _root_.solution (z : Fin D → ℂ) {s : ℝ} (hs : 0 < s) :
    (u '' (closedBall z s \ coordDiv S)).Nonempty := by
  obtain ⟨x, hx, hf, -⟩ := exists_far_point z hs
  exact ⟨u x, x, ⟨hx, not_mem_coordDiv_of hs hf⟩, rfl⟩
end ReciprocityTheory.AnForm.P.RegularChartScaling
