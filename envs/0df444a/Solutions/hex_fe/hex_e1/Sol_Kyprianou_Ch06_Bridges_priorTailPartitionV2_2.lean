-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.priorTailPartitionV2
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:14:14.553173+00:00
-- url     : https://prove2.me/submissions/dc27ae32-5bde-49ea-b22f-cc5a92d12ad0

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (s : NNReal) : Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) ∪ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) = Set.univ := by
  constructor
  · rw [Set.disjoint_left]
    intro a h1 h2
    exact absurd (show a.1 ≤ s from h1) (not_le.mpr (show s < a.1 from h2))
  · ext a
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_or_gt a.1 s
