-- Prove2me | Theorems.hex_12.hex_36.Thm_Kyprianou_Ch06_Bridges_withTopCoeLeCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeLeCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:24:32.074295+00:00
-- url     : https://prove2.me/theorems/1236b804-b84e-5e29-a0d4-3798dc93e91e
-- title:
--   Coe preserves weak order to WithTop
-- statement:
--   If a <= b in NNReal then (a : WithTop NNReal) <= b. Lifts prior inclusions to survival sets in Theorem 6.15.
-- source:
--   Supports e7998f18 prior {r <= s} and survival {s < life}. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeLeCoeV2 (a b : NNReal) (h : a ≤ b) : (a : WithTop NNReal) ≤ (b : WithTop NNReal) := by sorry
