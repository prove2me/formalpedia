-- Prove2me | Theorems.hex_46.hex_65.Thm_Kyprianou_Ch10_Grey_canonical_population_finite_marginals
-- name    : Kyprianou.Ch10.Grey.canonical_population_finite_marginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:36:50.006481+00:00
-- url     : https://prove2.me/theorems/4665707c-a81d-5c86-8dd0-66c5c1aa564c
-- title:
--   Compatible finite-time laws extend to a canonical population law
-- statement:
--   Take each finite collection of coordinates under a horizon containing their latest time, use the past-event consistency to ensure projectivity, then apply the compact projective extension.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.canonical_population_finite_marginals {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (Q : Time → Measure Ω) (hprob : ∀ t, IsProbabilityMeasure (Q t))
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A) :
    ∃ ν : Measure (Time → Mass), IsProbabilityMeasure ν ∧
      ∀ (t : Time) (J : Finset Time), (∀ j ∈ J, j ≤ t) →
        ν.map J.restrict = (Q t).map (fun w => fun j : J => Y.process j.1 w) := by sorry
