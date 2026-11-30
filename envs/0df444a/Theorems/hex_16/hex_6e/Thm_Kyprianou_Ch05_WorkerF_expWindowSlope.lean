-- Prove2me | Theorems.hex_16.hex_6e.Thm_Kyprianou_Ch05_WorkerF_expWindowSlope
-- name    : Kyprianou.Ch05.WorkerF.expWindowSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:35.510831+00:00
-- url     : https://prove2.me/theorems/166e8537-b344-4561-b819-9fee1d19a352
-- title:
--   expWindowSlope
-- statement:
--   Right-hand exponential difference quotient at zero.
-- source:
--   Kyprianou (2006), Exercise 5.8, independent atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.expWindowSlope (a : ℝ) :
    Tendsto (fun h : ℝ => (Real.exp (a*h)-1)/h)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds a)  := by
  sorry
