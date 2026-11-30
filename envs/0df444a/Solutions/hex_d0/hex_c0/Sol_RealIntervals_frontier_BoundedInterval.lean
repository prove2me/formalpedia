-- Prove2me | solution 1 for RealIntervals.frontier_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:38:25.868335+00:00
-- url     : https://prove2.me/submissions/9dad2fe7-8c99-4e75-825e-058f7592b006

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_0a.hex_17.Thm_RealIntervals_closure_BoundedInterval
import Theorems.hex_a2.hex_07.Thm_RealIntervals_interior_BoundedInterval
import Theorems.hex_0e.hex_42.Thm_RealIntervals_Icc_diff_Ioo
attribute [local simp] RealIntervals.interior_BoundedInterval
attribute [local simp] RealIntervals.Icc_diff_Ioo

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : frontier (BoundedInterval_as_set I) = {I.left_endpoint, I.right_endpoint} := by
  rw [frontier, closure_BoundedInterval I, interior_BoundedInterval I]
  exact Icc_diff_Ioo I.left_lt_right
end RealIntervals
