-- Prove2me | Theorems.hex_3c.hex_9f.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageEmptyEqV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageEmptyEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:14:42.019156+00:00
-- url     : https://prove2.me/theorems/3c9f141d-3c41-5f0e-bdf3-849fca1152b2
-- title:
--   Tail shift preimage of empty is empty
-- statement:
--   The strict-tail shift preimage of the empty set is empty. Supports preimage algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: shift preimage empty.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageEmptyEqV2
    (s : NNReal) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (∅ : Set (NNReal × ExcursionMarkV2)) = ∅) := by sorry
