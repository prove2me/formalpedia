-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailRestrictAddMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:31:31.034332+00:00
-- url     : https://prove2.me/submissions/c8322747-17e0-4138-b1ad-ea0b8be1f4e8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal)
    (hs : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 <= s}) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 <= s} + mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = mu := by
  have hcompl : {a : NNReal × ExcursionMarkV2 | s < a.1} = {a : NNReal × ExcursionMarkV2 | a.1 <= s}ᶜ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, MeasureTheory.Measure.restrict_add_restrict_compl hs]
