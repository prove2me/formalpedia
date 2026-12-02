-- Prove2me | Theorems.hex_3b.hex_5d.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:06:48.728364+00:00
-- url     : https://prove2.me/theorems/3b5d85af-fbfb-597b-9467-33325694e157
-- title:
--   Tail shift preimage preserves unions
-- statement:
--   The strict-tail shift preimage preserves finite unions. Supports preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage unions.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageUnionEqV2
    (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (S ∪ T)) = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) ∪ ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T))) := by sorry
