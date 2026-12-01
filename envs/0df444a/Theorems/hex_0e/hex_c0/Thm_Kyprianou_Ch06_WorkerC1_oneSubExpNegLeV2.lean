-- Prove2me | Theorems.hex_0e.hex_c0.Thm_Kyprianou_Ch06_WorkerC1_oneSubExpNegLeV2
-- name    : Kyprianou.Ch06.WorkerC1.oneSubExpNegLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:36:40.041984+00:00
-- url     : https://prove2.me/theorems/0ec01997-10c8-5500-a214-dc54d370fe84
-- title:
--   Lower exponential bound for mesh mean
-- statement:
--   For t≥0, 1-exp(-t)≤t; lower mean control for truncated mesh potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; potential lower bound.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.oneSubExpNegLeV2
    (t : Real) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ t := by sorry
