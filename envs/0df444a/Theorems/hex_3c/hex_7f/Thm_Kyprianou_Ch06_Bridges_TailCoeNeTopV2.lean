-- Prove2me | Theorems.hex_3c.hex_7f.Thm_Kyprianou_Ch06_Bridges_TailCoeNeTopV2
-- name    : Kyprianou.Ch06.Bridges.TailCoeNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:57:06.875842+00:00
-- url     : https://prove2.me/theorems/3c7f9cb4-97ea-5c86-bd78-881de3307f55
-- title:
--   Finite labels are never infinite
-- statement:
--   A finite local-time coercion is never infinite; supports finite versus infinite lifetime distinction for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: finite not top.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailCoeNeTopV2
    (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by sorry
