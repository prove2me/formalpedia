-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.markSumRangeZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:23.650405+00:00
-- url     : https://prove2.me/submissions/df8507a9-6182-4b25-a911-892e8ff54aee

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false
theorem solution (M : Nat → Real) : ∑ i ∈ Finset.range 0, M i = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
