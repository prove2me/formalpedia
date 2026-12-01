-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftInjOnSurvivingV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:02:14.816843+00:00
-- url     : https://prove2.me/submissions/bcc2044c-87bf-4a14-b147-d4e7dba8a333

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s a1 a2 : NNReal) (h1 : s ≤ a1) (h2 : s ≤ a2)
    (heq : a1 - s = a2 - s) : a1 = a2 := by
  have h1c : s + (a1 - s) = a1 :=
    Kyprianou.Ch06.Bridges.shiftAddSubCancelV2 s a1 h1
  have h2c : s + (a2 - s) = a2 :=
    Kyprianou.Ch06.Bridges.shiftAddSubCancelV2 s a2 h2
  calc a1 = s + (a1 - s) := h1c.symm
    _ = s + (a2 - s) := by rw [heq]
    _ = a2 := h2c
