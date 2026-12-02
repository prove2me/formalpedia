-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.sineLogTerm_tsum_eq_centralLogGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:15:28.193188+00:00
-- url     : https://prove2.me/submissions/8685852d-09fe-41b3-9b02-e432ec266106

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_93.hex_18.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_tsum

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (t : ℝ) :
    (∑' n : ℕ, sineLogTerm n t) =
      centralLogGenerating (Real.sin t ^ 2) := by
  rw [centralLogGenerating_eq_tsum]
  apply tsum_congr
  intro n
  unfold sineLogTerm
  rw [pow_mul]
end SquareMaximality.ClosedWalk
