-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.of_mulI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:33:41.708061+00:00
-- url     : https://prove2.me/submissions/93d6bf80-6bc1-4076-b5dd-695e2c2dd9ed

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
theorem _root_.solution (M N : LieI ι a) : Matrix.of (mulI M N) = Matrix.of M * Matrix.of N := rfl
end PositivityTheory.jumpWindows.ConjugationOnUnits
