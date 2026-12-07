-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.prodEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:23.008811+00:00
-- url     : https://prove2.me/submissions/f5765fc1-fade-4742-bfb4-bd73c246accd

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∏ i ∈ Finset.range 0, f i = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
