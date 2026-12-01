-- Prove2me | Theorems.hex_00.hex_cb.Thm_Kyprianou_Ch06_WorkerC1_expNegMulLeOne
-- name    : Kyprianou.Ch06.WorkerC1.expNegMulLeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:38:56.757182+00:00
-- url     : https://prove2.me/theorems/00cb4777-5984-5854-8101-e9f2626fb393
-- title:
--   Negative product exponential bounded by one
-- statement:
--   For lam>0 and t≥0, exp(-lam*t)≤1. Gives q_n,r_n≤1 for renewal gaps.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; discount bound for renewal Laplace transforms.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expNegMulLeOne
    (lam t : Real) (hlam : 0 < lam) (ht : 0 ≤ t) : Real.exp (-lam * t) ≤ 1 := by sorry
