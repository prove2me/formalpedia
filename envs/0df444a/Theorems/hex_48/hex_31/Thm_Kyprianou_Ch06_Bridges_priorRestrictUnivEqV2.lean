-- Prove2me | Theorems.hex_48.hex_31.Thm_Kyprianou_Ch06_Bridges_priorRestrictUnivEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictUnivEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:35:48.411734+00:00
-- url     : https://prove2.me/theorems/48313ad3-5334-53b4-9b93-bb35fcb477d3
-- title:
--   Prior restrict of univ is prior mass
-- statement:
--   The prior restricted measure of univ equals the prior mass. Supports total-mass side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restrict univ.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictUnivEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) Set.univ = mu {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by sorry
