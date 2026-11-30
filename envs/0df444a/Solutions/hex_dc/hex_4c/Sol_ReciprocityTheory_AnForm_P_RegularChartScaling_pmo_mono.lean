-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.RegularChartScaling.pmo_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:42.97663+00:00
-- url     : https://prove2.me/submissions/b370e886-b272-4139-9e50-6be2a176b62a

import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartB
import Theorems.hex_61.hex_87.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_bdd
import Theorems.hex_d0.hex_ef.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_pmo_nonempty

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
theorem _root_.solution (hub : ∀ x ∈ ball (0 : Fin D → ℂ) R \ coordDiv S, u x ≤ C₅) {z : Fin D → ℂ}
    {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') (hs' : closedBall z s' ⊆ ball 0 R) :
    pmoff S u z s ≤ pmoff S u z s' :=
  csSup_le_csSup (pmo_bdd hub hs') (pmo_nonempty z hs)
    (image_mono (sdiff_subset_sdiff_left (closedBall_subset_closedBall hss)))
end ReciprocityTheory.AnForm.P.RegularChartScaling
