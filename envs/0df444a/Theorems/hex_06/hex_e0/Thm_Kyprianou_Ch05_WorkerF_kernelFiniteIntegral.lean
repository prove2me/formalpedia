-- Prove2me | Theorems.hex_06.hex_e0.Thm_Kyprianou_Ch05_WorkerF_kernelFiniteIntegral
-- name    : Kyprianou.Ch05.WorkerF.kernelFiniteIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:46:35.234562+00:00
-- url     : https://prove2.me/theorems/06e0a9c8-2a2c-40b1-b26a-2ed9c55e4cc1
-- title:
--   kernelFiniteIntegral
-- statement:
--   Algebraic integral of the tilted jump kernel over a positive finite interval.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.kernelFiniteIntegral
    (a b z : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ v in (0 : ℝ)..z, a * Real.exp (a*(z-v)) * Real.exp (-b*v)) =
      a/(a+b) * (Real.exp (a*z)-Real.exp (-b*z))  := by
  sorry
