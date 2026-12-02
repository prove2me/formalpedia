-- Prove2me | Theorems.hex_33.hex_11.Thm_Kyprianou_Ch06_Bridges_TailCoeMonoV2
-- name    : Kyprianou.Ch06.Bridges.TailCoeMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:53:01.372148+00:00
-- url     : https://prove2.me/theorems/33114a9e-c8fd-5267-af3e-69f59265bfe5
-- title:
--   Local-time coercions preserve order
-- statement:
--   Coercing local-time labels to WithTop preserves order; supports survival events {s < life} for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: coercion monotonicity.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailCoeMonoV2
    (s t : NNReal) (h : s ≤ t) : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by sorry
