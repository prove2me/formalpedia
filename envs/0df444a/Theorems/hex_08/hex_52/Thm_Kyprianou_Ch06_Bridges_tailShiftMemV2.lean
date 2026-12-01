-- Prove2me | Theorems.hex_08.hex_52.Thm_Kyprianou_Ch06_Bridges_tailShiftMemV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftMemV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:22:37.794289+00:00
-- url     : https://prove2.me/theorems/08525101-7cda-5d8a-bf5f-f77c03efd8f6
-- title:
--   Strict tail membership implies nonstrict bound
-- statement:
--   A label strictly above s is also at least s. Used to link the strict tail {r>s} to the restore lemma in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: strict-to-nonstrict bridge for tail inversion. Small step toward e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailShiftMemV2 (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s < a.1) : s ≤ a.1 := by sorry
