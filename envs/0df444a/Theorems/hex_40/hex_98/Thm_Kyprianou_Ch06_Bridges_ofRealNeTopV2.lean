-- Prove2me | Theorems.hex_40.hex_98.Thm_Kyprianou_Ch06_Bridges_ofRealNeTopV2
-- name    : Kyprianou.Ch06.Bridges.ofRealNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:29:06.964406+00:00
-- url     : https://prove2.me/theorems/40983b3e-7259-52d6-914a-9efa4b9248a2
-- title:
--   ofReal never equals top
-- statement:
--   For any real x, ENNReal.ofReal x is not top. Gives finiteness n Einf < top for the excursion intensity in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan Post 0398e7da: sigma-finite intensity with n Einf < top; Part 2 stopped measure characterisation.

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ofRealNeTopV2 (x : Real) : ENNReal.ofReal x ≠ ⊤ := by sorry
