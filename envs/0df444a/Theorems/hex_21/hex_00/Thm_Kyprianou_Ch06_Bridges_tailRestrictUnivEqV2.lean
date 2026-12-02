-- Prove2me | Theorems.hex_21.hex_00.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnivEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictUnivEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:28:36.988537+00:00
-- url     : https://prove2.me/theorems/2100f5b8-fe3d-52c1-9737-e9edab011323
-- title:
--   Tail restrict of univ is tail mass
-- statement:
--   The tail restricted measure of univ equals the tail mass. Supports total-mass side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restrict univ.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictUnivEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) Set.univ = mu {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
