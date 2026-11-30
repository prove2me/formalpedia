-- Prove2me | Theorems.hex_14.hex_22.Thm_Kyprianou_Ch06_Bridges_genericDeleteConstant
-- name    : Kyprianou.Ch06.Bridges.genericDeleteConstant
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:51:55.283964+00:00
-- url     : https://prove2.me/theorems/14222136-806c-543a-af65-4eb317d9e09d
-- title:
--   genericDeleteConstant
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

theorem Kyprianou.Ch06.Bridges.genericDeleteConstant
    {Ω ι E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [DecidableEq ι] [Zero E]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (f : ι → Ω → E) (k : ι)
    (hconst : f k = fun _ => 0)
    (hrest : ∀ (S : Finset ι), k ∉ S →
      ∀ (A : ι → Set E), (∀ i ∈ S, MeasurableSet (A i)) →
      P (⋂ i ∈ S, f i ⁻¹' A i) =
        ∏ i ∈ S, P (f i ⁻¹' A i)) :
    ProbabilityTheory.iIndepFun f P := by
  sorry
