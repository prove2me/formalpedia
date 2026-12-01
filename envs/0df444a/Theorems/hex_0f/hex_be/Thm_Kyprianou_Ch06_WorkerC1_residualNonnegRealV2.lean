-- Prove2me | Theorems.hex_0f.hex_be.Thm_Kyprianou_Ch06_WorkerC1_residualNonnegRealV2
-- name    : Kyprianou.Ch06.WorkerC1.residualNonnegRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:49:49.217992+00:00
-- url     : https://prove2.me/theorems/0fbec54b-13a9-57c4-ab22-9c183c6d8166
-- title:
--   Residual product nonnegativity
-- statement:
--   Residual (a+b)*mu.real E is nonnegative; supports truncated potential comparison remainders.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; remainder nonnegativity.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.residualNonnegRealV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b : NNReal) (E : Set α) : 0 ≤ ((a : Real) + b) * μ.real E := by sorry
