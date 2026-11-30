-- Prove2me | Theorems.hex_28.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_finiteMeshUndiscountDifference
-- name    : Kyprianou.Ch06.WorkerC1.finiteMeshUndiscountDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:34:26.609276+00:00
-- url     : https://prove2.me/theorems/285c5f4e-8869-5a80-b036-6fb03817cbaf
-- title:
--   Inverse exponential discount bound for differences of finite mesh counts
-- statement:
--   For two finite meshes of times bounded by a horizon, the difference of their weighted counts is bounded by twice the exponential of the horizon times any uniform bound on their discounted cumulative difference.
-- source:
--   Abel summation for finite mesh local time convergence.

import Theorems.hex_29.hex_6a.Thm_Kyprianou_Ch06_WorkerC1_finiteExponentialUndiscountBound
import Mathlib.Analysis.Complex.Exponential
open Set
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.finiteMeshUndiscountDifference
    (U V : Finset NNReal) (c d : Real) (b : NNReal) (e : Real)
    (he : 0 ≤ e) (hU : ∀ u ∈ U, u ≤ b) (hV : ∀ v ∈ V, v ≤ b)
    (h : ∀ t : NNReal,
      |c * ∑ u ∈ U.filter (fun u => u ≤ t), Real.exp (-(u : Real)) -
       d * ∑ v ∈ V.filter (fun v => v ≤ t), Real.exp (-(v : Real))| ≤ e) :
    |c * (U.card : Real) - d * (V.card : Real)| ≤ 2 * Real.exp (b : Real) * e := by
  sorry
