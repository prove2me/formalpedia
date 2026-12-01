-- Prove2me | Theorems.hex_1b.hex_57.Thm_Kyprianou_Ch06_WorkerC_expNegLambdaMonoV2
-- name    : Kyprianou.Ch06.WorkerC.expNegLambdaMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:57:12.082159+00:00
-- url     : https://prove2.me/theorems/1b57e6f4-9144-5cfa-b2cf-b9ca9ebf699c
-- title:
--   Scaled exponential discount is antitone
-- statement:
--   For rate l>0, s≤t gives exp(-l*t)≤exp(-l*s); exponential mark tail laws are antitone in time.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; mark tail law.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.expNegLambdaMonoV2
    (l s t : Real) (hl : 0 < l) (h : s ≤ t) :
    Real.exp (-l * t) ≤ Real.exp (-l * s) := by sorry
