-- Prove2me | Theorems.hex_2f.hex_d0.Thm_Kyprianou_Ch06_WorkerC1_residualCoeffNonnegV2
-- name    : Kyprianou.Ch06.WorkerC1.residualCoeffNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:54:45.453534+00:00
-- url     : https://prove2.me/theorems/2fd08f75-1e51-5797-9cb3-59c2d8d3bdec
-- title:
--   Residual coefficient times set mass is nonneg
-- statement:
--   Residual (c_n+c_m)*P(E) is nonneg; bounds the mesh error term in the Z_n-Z_m estimate.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; residual estimate.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.residualCoeffNonnegV2
    {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (a b : NNReal) (E : Set α) : 0 ≤ ((a : Real) + b) * μ.real E := by sorry
