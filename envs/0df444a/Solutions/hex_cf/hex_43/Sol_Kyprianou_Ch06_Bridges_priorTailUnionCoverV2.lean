-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailUnionCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:01:36.935303+00:00
-- url     : https://prove2.me/submissions/16385758-20cb-4e9e-b474-06147bfe68ba

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :
      Set (NNReal × ExcursionMarkV2)) ∪ ({a : NNReal × ExcursionMarkV2 | s < a.1} :
      Set (NNReal × ExcursionMarkV2)) = Set.univ := by
  ext a
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact Or.symm (lt_or_ge _ _)
