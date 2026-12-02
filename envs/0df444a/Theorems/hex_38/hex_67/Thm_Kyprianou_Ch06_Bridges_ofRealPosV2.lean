-- Prove2me | Theorems.hex_38.hex_67.Thm_Kyprianou_Ch06_Bridges_ofRealPosV2
-- name    : Kyprianou.Ch06.Bridges.ofRealPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:16:01.099581+00:00
-- url     : https://prove2.me/theorems/3867e951-d400-5a17-ba4d-b3c50c2b1331
-- title:
--   OfReal positivity for positive rate
-- statement:
--   Positive killing rate gives positive intensity mass; supports strict positivity of infinite-mark intensity.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; positive-rate positivity.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealPosV2
    (q : Real) (hq : 0 < q) : 0 < ENNReal.ofReal q := by sorry
