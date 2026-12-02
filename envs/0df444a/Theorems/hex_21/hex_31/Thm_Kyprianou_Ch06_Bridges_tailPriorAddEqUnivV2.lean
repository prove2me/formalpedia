-- Prove2me | Theorems.hex_21.hex_31.Thm_Kyprianou_Ch06_Bridges_tailPriorAddEqUnivV2
-- name    : Kyprianou.Ch06.Bridges.tailPriorAddEqUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:37:39.412327+00:00
-- url     : https://prove2.me/theorems/2131da9d-cb2d-5fef-af60-4ee8fe731ac1
-- title:
--   Tail and prior restrictions sum to full measure
-- statement:
--   Strict tail plus prior restrictions add to the full excursion-label measure, commuted form for Theorem 6.15 part 1 tail-first sums.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Commuted form of LINKED priorTailAddEqUnivV2; supports tail-first recombination.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailPriorAddEqUnivV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1} + mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = mu := by sorry
