-- Prove2me | Theorems.hex_3c.hex_fd.Thm_Kyprianou_Ch07_Bridges_discountedNonnegativeSeriesExponentialBounds
-- name    : Kyprianou.Ch07.Bridges.discountedNonnegativeSeriesExponentialBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:36:10.669278+00:00
-- url     : https://prove2.me/theorems/3cfd865e-ed35-5463-b961-024c56a53e43
-- title:
--   Undiscounted series finiteness and uniform positive discounted exponential bounds
-- statement:
--   Discounted coefficients are summable by comparison with a geometric series. A finite undiscounted sum uniformly bounds the discounted sums from above and hence their negative exponentials from below. Conversely, a positive uniform bound on the exponential yields a bound on every discounted partial sum after taking logarithms; send the discount to one in each finite sum and take the supremum of the undiscounted partial sums.
-- source:
--   Kyprianou (2006), Theorem 7.1; Abelian limit of geometric persistence.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.discountedNonnegativeSeriesExponentialBounds (b : Nat → Real) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1) :
    ((∑' n, ENNReal.ofReal (b n)) < ⊤ →
      ∃ c : Real, 0 < c ∧ ∀ q : Real, 0 < q → q < 1 →
        c ≤ Real.exp (-(∑' n : Nat, q^(n+1)*b n))) ∧
    (∀ c : Real, 0 < c →
      (∀ q : Real, 0 < q → q < 1 →
        c ≤ Real.exp (-(∑' n : Nat, q^(n+1)*b n))) →
      (∑' n, ENNReal.ofReal (b n)) ≤ ENNReal.ofReal (-Real.log c)) := by
  sorry
