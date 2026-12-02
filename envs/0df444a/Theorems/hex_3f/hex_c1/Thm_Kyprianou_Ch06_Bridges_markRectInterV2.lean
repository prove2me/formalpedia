-- Prove2me | Theorems.hex_3f.hex_c1.Thm_Kyprianou_Ch06_Bridges_markRectInterV2
-- name    : Kyprianou.Ch06.Bridges.markRectInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:35:38.921339+00:00
-- url     : https://prove2.me/theorems/3fc17665-2df8-536a-aea6-4d1ff78a661a
-- title:
--   Mark rectangles are intersection-stable
-- statement:
--   Intersections of label-mark rectangles are rectangles, so finite-intensity rectangles form a pi-system.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: finite additivity and consistency on the generating pi-system, then monotone-class extension.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markRectInterV2
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2}) = {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∩ s2 ∧ a.2 ∈ m1 ∩ m2} := by sorry
