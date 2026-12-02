-- Prove2me | Theorems.hex_2e.hex_70.Thm_Kyprianou_Ch06_Bridges_priorSdiffTailEqPriorV2
-- name    : Kyprianou.Ch06.Bridges.priorSdiffTailEqPriorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:44:49.481385+00:00
-- url     : https://prove2.me/theorems/2e702f90-ab5a-5cd1-a55e-00c6725b78cd
-- title:
--   Prior minus tail equals prior
-- statement:
--   Removing strict tail labels from prior labels leaves prior unchanged, for Theorem 6.15 part 1 separation.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Uses LINKED partition disjointness.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorSdiffTailEqPriorV2
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} \ {a : NNReal × ExcursionMarkV2 | s < a.1} = {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
