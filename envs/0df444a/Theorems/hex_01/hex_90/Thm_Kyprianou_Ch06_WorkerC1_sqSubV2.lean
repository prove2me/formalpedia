-- Prove2me | Theorems.hex_01.hex_90.Thm_Kyprianou_Ch06_WorkerC1_sqSubV2
-- name    : Kyprianou.Ch06.WorkerC1.sqSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:04:25.134385+00:00
-- url     : https://prove2.me/theorems/0190924f-0f84-4df1-83bd-0527d6c2c85b
-- title:
--   Square of difference expansion
-- statement:
--   Squared difference expands; pointwise algebra for L2 Cauchy of V_n-V_m.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; Cauchy algebra.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.sqSubV2
    (a b : Real) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by sorry
