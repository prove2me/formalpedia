-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailPartitionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:05:33.220571+00:00
-- url     : https://prove2.me/submissions/13a0a40f-8f9d-4aad-90b2-1962a3427722

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_95.hex_d8.Thm_Kyprianou_Ch06_Bridges_priorTailLabelDisjointV2
import Theorems.hex_cf.hex_43.Thm_Kyprianou_Ch06_Bridges_priorTailUnionCoverV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    Disjoint ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :
      Set (NNReal × ExcursionMarkV2)) ({a : NNReal × ExcursionMarkV2 | s < a.1} :
      Set (NNReal × ExcursionMarkV2)) ∧ ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :
      Set (NNReal × ExcursionMarkV2)) ∪ ({a : NNReal × ExcursionMarkV2 | s < a.1} :
      Set (NNReal × ExcursionMarkV2)) = Set.univ := by
  exact ⟨Kyprianou.Ch06.Bridges.priorTailLabelDisjointV2 s,
    Kyprianou.Ch06.Bridges.priorTailUnionCoverV2 s⟩
