-- Prove2me | Theorems.hex_23.hex_84.Thm_Kyprianou_Ch06_Bridges_priorTailCrossRestrictEqZeroV2
-- name    : Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:32:46.509681+00:00
-- url     : https://prove2.me/theorems/2384b367-0a3c-5f04-84af-60ef8bca062d
-- title:
--   Cross restriction of prior to tail vanishes
-- statement:
--   Restricting first to prior labels then to strict tail labels gives the zero measure. Cross-restriction vanishing for Theorem 6.15 part 1 prior/tail separation.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Uses LINKED partition disjointness and double-restrict collapse; isolates prior configuration from tail.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}).restrict {a : NNReal × ExcursionMarkV2 | s < a.1} = 0 := by sorry
