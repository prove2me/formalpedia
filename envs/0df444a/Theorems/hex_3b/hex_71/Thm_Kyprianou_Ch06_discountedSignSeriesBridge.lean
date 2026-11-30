-- Prove2me | Theorems.hex_3b.hex_71.Thm_Kyprianou_Ch06_discountedSignSeriesBridge
-- name    : Kyprianou.Ch06.discountedSignSeriesBridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:43:35.239335+00:00
-- url     : https://prove2.me/theorems/3b712d84-81b3-5a6d-9920-011af83deae2
-- title:
--   Discounted probability series and ENNReal bridge
-- statement:
--   The geometrically discounted probability series equals its extended nonnegative representation and obeys the exponential comparisons.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem discountedSignSeriesBridge (a : Nat → ENNReal) (ha : ∀ n, a n≤1) (h : Real) (hh : 0<h) :
    let F := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*
      (ENNReal.ofReal (Real.exp (-((n+1:Real)*h)))*a n)
    let b := ∑' n : Nat, (Real.exp (-h))^(n+1)/(n+1:Real)*(a n).toReal
    F=ENNReal.ofReal b ∧ F<⊤ ∧
      (∀ C : Real, Real.exp (-b)≥Real.exp (-C) → F≤ENNReal.ofReal C) ∧
      (∀ M : ENNReal, M<⊤ → Real.exp (-b)≤Real.exp (-M.toReal) → M≤F) := by
  sorry
end Kyprianou.Ch06
