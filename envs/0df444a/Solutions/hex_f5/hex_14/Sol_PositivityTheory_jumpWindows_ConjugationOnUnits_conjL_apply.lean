-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.conjL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:11.266233+00:00
-- url     : https://prove2.me/submissions/256bf02c-b5da-48a9-8bdf-96b4f53013e7

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits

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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution (A B Z : LieI ι a) : conjL A B Z = mulI A (mulI Z B) := rfl
end PositivityTheory.jumpWindows.ConjugationOnUnits
