-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:28:18.14536+00:00
-- url     : https://prove2.me/submissions/c3ff6f73-482d-4217-b3d7-3abd1dad4ef1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s ≤ a.1) : (a.1 - s) + s = a.1 := by
  exact tsub_add_cancel_of_le h
