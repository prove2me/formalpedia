-- Prove2me | Theorems.hex_34.hex_6c.Thm_Kyprianou_Ch06_measurableRightGridApproximation
-- name    : Kyprianou.Ch06.measurableRightGridApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:47:44.797802+00:00
-- url     : https://prove2.me/theorems/346c68d0-b061-51ef-a2a9-ce91fb1fa245
-- title:
--   Measurable right-grid approximation
-- statement:
--   Construct a countable measurable approximation of each nonnegative time from the right, converging within its closed upper half-line.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem measurableRightGridApproximation :
    ∃ (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal),
      (∀ k, Measurable (idx k)) ∧
      (∀ t k, t ≤ grid k (idx k t)) ∧
      (∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t)) := by
  sorry
end Kyprianou.Ch06
