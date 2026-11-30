-- Prove2me | solution 1 for P2M_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont__05f15422348b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:47:34.320883+00:00
-- url     : https://prove2.me/submissions/a7074820-ab72-4745-8813-5cf8f98f0b27

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_d6.hex_9a.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type}
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution {Y : Type} [TopologicalSpace Y] {f g : Y → LieI ι a} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun y => mulI (f y) (g y)) :=
  e_mulI_cont.comp (hf.prodMk hg)
end PositivityTheory.jumpWindows.UnitChartOperator
