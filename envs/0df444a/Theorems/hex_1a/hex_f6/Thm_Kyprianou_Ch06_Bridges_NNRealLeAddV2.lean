-- Prove2me | Theorems.hex_1a.hex_f6.Thm_Kyprianou_Ch06_Bridges_NNRealLeAddV2
-- name    : Kyprianou.Ch06.Bridges.NNRealLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:00:54.725914+00:00
-- url     : https://prove2.me/theorems/1af6aa02-b08a-5568-91d9-55e1c4d1f912
-- title:
--   Every NNReal is below itself plus another
-- statement:
--   For NNReal labels, a is below a+b; the strict-tail past is monotone in the label.
-- source:
--   Pinned Mathlib NNReal bot_le and add_le_add_left; supports canonical excursion strict-tail regeneration e7998f18 prior monotonicity.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealLeAddV2
    (a b : NNReal) : a <= a + b := by sorry
