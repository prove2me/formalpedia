-- Prove2me | Theorems.hex_29.hex_6a.Thm_Kyprianou_Ch06_WorkerC1_finiteExponentialUndiscountBound
-- name    : Kyprianou.Ch06.WorkerC1.finiteExponentialUndiscountBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:26:41.944969+00:00
-- url     : https://prove2.me/theorems/296a3385-282b-572a-8bc4-18ac4bf170d9
-- title:
--   Finite exponential undiscounting bound from bounded signed cumulative totals
-- statement:
--   For finitely supported signed masses at nonnegative times up to a fixed horizon, a uniform bound on their cumulative totals controls the exponentially undiscounted total by twice the exponential of the horizon times that bound.
-- source:
--   Finite summation by parts for discounted maximum-contact mesh counts.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.finiteExponentialUndiscountBound
    (U : Finset NNReal) (a : NNReal → Real) (b : NNReal) (e : Real)
    (he : 0 ≤ e) (hb : ∀ u ∈ U, u ≤ b)
    (h : ∀ t : NNReal, |∑ u ∈ U.filter (fun u => u ≤ t), a u| ≤ e) :
    |∑ u ∈ U, Real.exp (u : Real) * a u| ≤ 2 * Real.exp (b : Real) * e := by
  sorry
