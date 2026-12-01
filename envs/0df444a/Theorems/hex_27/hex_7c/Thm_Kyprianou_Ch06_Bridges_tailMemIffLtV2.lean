-- Prove2me | Theorems.hex_27.hex_7c.Thm_Kyprianou_Ch06_Bridges_tailMemIffLtV2
-- name    : Kyprianou.Ch06.Bridges.tailMemIffLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:07:07.686165+00:00
-- url     : https://prove2.me/theorems/277cbf07-2071-541e-a950-91adbc17961b
-- title:
--   Tail membership is strict inequality
-- statement:
--   Membership in the strict tail label set is exactly the strict label inequality.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; tail membership unfolding avoiding deprecated set lemmas, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailMemIffLtV2 (s : NNReal) (a : NNReal × ExcursionMarkV2) : (a ∈ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2))) ↔ s < a.1 := by sorry
