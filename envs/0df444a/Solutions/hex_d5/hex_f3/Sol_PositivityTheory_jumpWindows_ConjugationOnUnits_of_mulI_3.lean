-- Prove2me | solution 3 for PositivityTheory.jumpWindows.ConjugationOnUnits.of_mulI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:59.429878+00:00
-- url     : https://prove2.me/submissions/6f0526f8-3065-4cb3-9484-08bf9c37530d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.of; try unfold mulI; first | rfl | ring | abel | norm_num | simp_all | grind)
