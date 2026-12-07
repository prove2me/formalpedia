-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.ontoWeight_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:52:03.014553+00:00
-- url     : https://prove2.me/submissions/579067cd-11dd-427b-8ba9-9eb4378802a0

import Definitions.hex_34.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfC
import Definitions.hex_09.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPf
import Theorems.hex_59.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_inFF_of
import Theorems.hex_09.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_comp_cpt_diffOn
import Theorems.hex_ce.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_PsK_cpt_cdAt
import Theorems.hex_9c.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_PsK_levi
import Theorems.hex_76.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_WSk_eq_exp
import Theorems.hex_96.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_WSk_lower
import Theorems.hex_5f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_WSk_metric
import Theorems.hex_b2.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_exists_s_ne
import Theorems.hex_c4.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_s_diffOn
import Theorems.hex_fa.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_sums_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Metric
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution (hLU : LocalUnfoldBStatement (E := E)) : OntoWeightStatement (E := E) := by
  intro r X Xa Fl hPD _ bb m _ _ hlevi _ x0 hx0 FF hFF
  obtain ⟨k0, z0, hz0, hs0⟩ := exists_s_ne Fl x0 hx0
  refine ⟨PsK Xa Fl, fun z => Fl.s k0 (cpt X x0 z), WSk_metric Xa Fl, WSk_lower Xa Fl,
    IW.comp_cpt_diffOn X (s_diffOn Fl k0) x0, ⟨z0, hz0, hs0⟩, fun z hz => ?_, fun z hz hg1 => ?_,
    fun z hz hg1 ξ => ?_, fun g hg hint hv => ?_⟩
  · exact (PsK_cpt_cdAt Fl x0 k0 hz).contDiffWithinAt
  · exact WSk_eq_exp Xa Fl hz (sums_pos Fl hg1)
  · exact PsK_levi Fl x0 k0 m (hlevi x0 hx0) ⟨hz, hg1⟩ ξ
  · exact inFF_of hLU Fl hPD x0 hx0 FF hFF g hg hint hv
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
