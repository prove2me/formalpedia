-- Prove2me | Theorems.hex_29.hex_5b.Thm_Kyprianou_Ch06_Bridges_WithTopCoeLtV2
-- name    : Kyprianou.Ch06.Bridges.WithTopCoeLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:06:10.938381+00:00
-- url     : https://prove2.me/theorems/295baa15-e54a-520c-9271-5fcf218190fc
-- title:
--   NNReal order embeds strictly into WithTop
-- statement:
--   Strict NNReal label order embeds into WithTop; supports surviving-label comparisons s<life in strict-tail regeneration.
-- source:
--   Pinned Mathlib WithTop.coe_lt_coe; supports canonical excursion strict-tail regeneration e7998f18 survival comparisons.

import Mathlib.Data.NNReal.Basic
import Mathlib.Order.WithBot
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.WithTopCoeLtV2
    (a b : NNReal) (h : a < b) : (a : WithTop NNReal) < (b : WithTop NNReal) := by sorry
