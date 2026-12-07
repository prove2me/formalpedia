-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailSdiffPriorInterPriorEqEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:01:06.59848+00:00
-- url     : https://prove2.me/submissions/6b9daa6a-c0fa-4076-93bd-0f3356aa99d0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
