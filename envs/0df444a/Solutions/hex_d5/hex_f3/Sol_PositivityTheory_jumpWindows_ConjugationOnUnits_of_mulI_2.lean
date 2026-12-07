-- Prove2me | solution 2 for PositivityTheory.jumpWindows.ConjugationOnUnits.of_mulI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:49.521519+00:00
-- url     : https://prove2.me/submissions/fbed48b4-b101-4c23-ad35-80aa09332b6e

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
theorem solution (M N : LieI ι a) : Matrix.of (mulI M N) = Matrix.of M * Matrix.of N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
