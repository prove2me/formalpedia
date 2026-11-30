-- Prove2me | solution 1 for RealIntervals.isBoundedInterval_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:39.336774+00:00
-- url     : https://prove2.me/submissions/de2a5ab6-bd84-43b1-a6e4-0e99a443b36f

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (a b : ℝ) (lt : a < b) : isBoundedInterval (Ioc a b) := by
  use ⟨a, b, lt, IocKind⟩; simp only [BoundedInterval_as_set]
end RealIntervals
