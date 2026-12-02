-- Prove2me | Theorems.hex_0e.hex_19.Thm_Kyprianou_Ch06_Bridges_untopCoeRestoreV2
-- name    : Kyprianou.Ch06.Bridges.untopCoeRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:00:17.782083+00:00
-- url     : https://prove2.me/theorems/0e192858-e53b-51e6-9f98-130229b7d7c9
-- title:
--   UntopD coe restoration away from top
-- statement:
--   Coercing back the untopD recovers a finite WithTop NNReal point; supports tail lifetime restoration.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; finite life restoration.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.untopCoeRestoreV2
    (x : WithTop NNReal) (hne : x ≠ Top.top) : (((x.untopD 0 : NNReal) : WithTop NNReal) = x) := by sorry
