-- Prove2me | Theorems.hex_44.hex_8c.Thm_Kyprianou_Ch06_WorkerC_restrictedLawLimitUnderContactApproximation
-- name    : Kyprianou.Ch06.WorkerC.restrictedLawLimitUnderContactApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:22:15.516778+00:00
-- url     : https://prove2.me/theorems/448c5d64-f1d0-5dc5-9fa9-213e7d8bcae0
-- title:
--   Restricted law factorisation passes to varying-event almost sure limits
-- statement:
--   On a probability space, if measurable restricting events eventually agree almost surely with a limiting event and measurable random variables converge almost surely on that event, any common restricted law factorisation of the approximations passes to the limiting restricted law on a metric Borel space.
-- source:
--   Local-time stopping approximation; dominated convergence of bounded continuous tests

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

/-- Restricted law factorisations pass to almost sure limits even when
the restricting events vary and only eventually agree pointwise. -/

theorem Kyprianou.Ch06.WorkerC.restrictedLawLimitUnderContactApproximation {Omega E : Type} [MeasurableSpace Omega]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Nat → Omega → E) (V Z : Omega → E)
    (hY : ∀ n, Measurable (Y n)) (hV : Measurable V) (hZ : Measurable Z)
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n)) (hA : MeasurableSet A)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → Tendsto (fun n => Y n w) atTop (nhds (V w)))
    (hLaw : ∀ n, (P.restrict (D n)).map (Y n) = P (D n) • P.map Z) :
    (P.restrict A).map V = P A • P.map Z := by
  sorry
