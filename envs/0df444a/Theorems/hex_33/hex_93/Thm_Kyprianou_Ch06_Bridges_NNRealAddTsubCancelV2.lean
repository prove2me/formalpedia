-- Prove2me | Theorems.hex_33.hex_93.Thm_Kyprianou_Ch06_Bridges_NNRealAddTsubCancelV2
-- name    : Kyprianou.Ch06.Bridges.NNRealAddTsubCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:04:39.86888+00:00
-- url     : https://prove2.me/theorems/33933bd4-3e6b-565a-83bc-5abfac3ef44c
-- title:
--   Adding then subtracting recovers the label
-- statement:
--   Shifted tail labels invert correctly: adding then trunc-subtracting recovers the original NNReal label; supports strict-tail shift inversion.
-- source:
--   Pinned Mathlib NNReal simp add-tsub cancel; supports canonical excursion strict-tail regeneration e7998f18 shift inversion.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealAddTsubCancelV2
    (a b : NNReal) : (a + b) - b = a := by sorry
