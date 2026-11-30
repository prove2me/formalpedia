-- Prove2me | solution 1 for RealIntervals.isBoundedInterval_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:51.397782+00:00
-- url     : https://prove2.me/submissions/06137f51-0c33-4535-9050-4a9acba67682

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (a b : ℝ) (lt : a < b) : isBoundedInterval (Ico a b) := by
  use ⟨a, b, lt, IcoKind⟩; simp only [BoundedInterval_as_set]
end RealIntervals
