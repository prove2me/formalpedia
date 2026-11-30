-- Prove2me | Theorems.hex_0a.hex_94.Thm_Kyprianou_Ch06_Bridges_genericRectangleIndependence
-- name    : Kyprianou.Ch06.Bridges.genericRectangleIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:51:53.590411+00:00
-- url     : https://prove2.me/theorems/0a94cd4e-8a00-531c-bb93-6e50c7fc4947
-- title:
--   genericRectangleIndependence
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem Kyprianou.Ch06.Bridges.genericRectangleIndependence
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] 
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (n : Nat) (f : Fin n → Ω → E)
    (hrect : ∀ A : Fin n → Set E,
      (∀ i, MeasurableSet (A i)) →
      P {ω | ∀ i : Fin n, f i ω ∈ A i} =
        ∏ i : Fin n, P {ω | f i ω ∈ A i}) :
    ProbabilityTheory.iIndepFun f P := by
  sorry
