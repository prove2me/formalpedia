-- Prove2me | Theorems.hex_30.hex_ec.Thm_Kyprianou_Ch06_monotoneLaplaceZeroAtomCriterion
-- name    : Kyprianou.Ch06.monotoneLaplaceZeroAtomCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:10:57.690502+00:00
-- url     : https://prove2.me/theorems/30ec6c4c-2c05-481e-96d8-c876c2fc7904
-- title:
--   Monotone Laplace exponent zero-atom criterion
-- statement:
--   Dominated convergence identifies the limiting Laplace transform with the zero atom; monotone convergence identifies divergence of the limiting nonnegative exponent, giving the equivalence.
-- source:
--   Kyprianou (2006), Exercise 6.8, solutions pp. 333–334

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem monotoneLaplaceZeroAtomCriterion {Omega T : Type} [MeasurableSpace Omega] [MeasurableSpace T]
    (P : Measure Omega) [IsProbabilityMeasure P] (M : Measure T)
    (Y : Omega → Real) (hY : Measurable Y) (hpos : ∀ᵐ w ∂P, 0 ≤ Y w)
    (a : Nat → T → ENNReal) (ha : ∀ n, Measurable (a n))
    (hmono : Monotone a) (hfin : ∀ n, (∫⁻ t, a n t ∂M) ≠ ⊤)
    (hLaplace : ∀ n : Nat, (∫ w, Real.exp (-(n : Real) * Y w) ∂P) =
      Real.exp (- (∫⁻ t, a n t ∂M).toReal)) :
    P {w | Y w = 0} = 0 ↔ (∫⁻ t, (⨆ n, a n t) ∂M) = ⊤ := by
  sorry
end Kyprianou.Ch06
