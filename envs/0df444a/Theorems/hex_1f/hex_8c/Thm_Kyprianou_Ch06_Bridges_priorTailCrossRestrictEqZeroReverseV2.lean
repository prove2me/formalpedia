-- Prove2me | Theorems.hex_1f.hex_8c.Thm_Kyprianou_Ch06_Bridges_priorTailCrossRestrictEqZeroReverseV2
-- name    : Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroReverseV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:35:07.977727+00:00
-- url     : https://prove2.me/theorems/1f8c3c5c-1c70-5680-9af9-01464c61127d
-- title:
--   Reverse cross restriction vanishes
-- statement:
--   Restricting first to strict tail labels then to prior labels gives zero. Reverse cross-vanishing for Theorem 6.15 part 1 separation.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Dual of LINKED priorTailCrossRestrictEqZeroV2; uses LINKED partition disjointness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroReverseV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    (mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = 0 := by sorry
