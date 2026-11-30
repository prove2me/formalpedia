-- Prove2me | Theorems.hex_2c.hex_5d.Thm_Kyprianou_Ch05_creepingRootSeparationV1
-- name    : Kyprianou.Ch05.creepingRootSeparationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:18.898319+00:00
-- url     : https://prove2.me/theorems/2c5d5539-1dc5-4dbe-9b93-6162ce0725ca
-- title:
--   creepingRootSeparationV1
-- statement:
--   A point strictly between the roots makes the product positive, contradicting the quadratic inequality.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingRootSeparationV1 (a c : ℝ) (hc : 3 / 4 < c)
    (h : a * (1 - a) ≤ 1 - c) :
    a ≤ 1 / 2 - Real.sqrt (c - 3 / 4) ∨
    1 / 2 + Real.sqrt (c - 3 / 4) ≤ a := by sorry
