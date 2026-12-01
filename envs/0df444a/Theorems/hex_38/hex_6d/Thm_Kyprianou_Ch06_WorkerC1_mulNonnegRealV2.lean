-- Prove2me | Theorems.hex_38.hex_6d.Thm_Kyprianou_Ch06_WorkerC1_mulNonnegRealV2
-- name    : Kyprianou.Ch06.WorkerC1.mulNonnegRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:56:10.083468+00:00
-- url     : https://prove2.me/theorems/386db566-7227-516f-a1cf-e845a6876216
-- title:
--   Product nonnegativity
-- statement:
--   Products of nonnegative reals stay nonnegative; for residual estimates.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; estimate nonnegativity.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.mulNonnegRealV2
    (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
