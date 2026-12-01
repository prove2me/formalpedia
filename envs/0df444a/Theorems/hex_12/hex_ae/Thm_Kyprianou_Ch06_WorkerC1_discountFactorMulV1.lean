-- Prove2me | Theorems.hex_12.hex_ae.Thm_Kyprianou_Ch06_WorkerC1_discountFactorMulV1
-- name    : Kyprianou.Ch06.WorkerC1.discountFactorMulV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:40:34.186893+00:00
-- url     : https://prove2.me/theorems/12ae5d51-9ae4-5fc9-8c65-b043599b1e2c
-- title:
--   Discount factor multiplicativity for renewal contact mesh
-- statement:
--   Exponential discount factor splits multiplicatively over summed delays. Isolates the f(a+b)=f(a)f(b) renewal factorisation used for V_n moment and cross-mesh estimates in 93e42.
-- source:
--   Kyprianou (2006) Theorem 6.7 regular-branch renewal; board 0d1689fc strong-Markov delayed-gap factorisation.

import Mathlib.Analysis.SpecialFunctions.Exponential
open Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.WorkerC1.discountFactorMulV1
    (s t : Real) : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by sorry
