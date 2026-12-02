-- Prove2me | Theorems.hex_1f.hex_cd.Thm_Kyprianou_Ch06_WorkerC1_mulSubV2
-- name    : Kyprianou.Ch06.WorkerC1.mulSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:06:50.72072+00:00
-- url     : https://prove2.me/theorems/1fcd5cda-532c-58aa-8e84-14692ce32f11
-- title:
--   Right distributivity over subtraction
-- statement:
--   Differences distribute on the right; expands (V_n-V_m) scaling for Cauchy bounds.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; difference distributivity.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.mulSubV2
    (a b c : Real) : (a - b) * c = a * c - b * c := by sorry
