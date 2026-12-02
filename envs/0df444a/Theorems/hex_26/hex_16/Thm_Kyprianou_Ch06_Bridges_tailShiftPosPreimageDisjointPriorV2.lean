-- Prove2me | Theorems.hex_26.hex_16.Thm_Kyprianou_Ch06_Bridges_tailShiftPosPreimageDisjointPriorV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPosPreimageDisjointPriorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:53:07.399162+00:00
-- url     : https://prove2.me/theorems/26160017-824c-578f-bb27-734925840215
-- title:
--   Positive-fiber preimage is disjoint from the prior set
-- statement:
--   The shift preimage of any positive-fiber set meets the prior label set in nothing, since prior labels map to zero. Combines the zero-fiber and positive-fiber inclusions toward strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Fiber disjointness for positive preimages.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPosPreimageDisjointPriorV2
    (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    T ⊆ {b : NNReal × ExcursionMarkV2 | 0 < b.1} → (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by sorry
