-- Prove2me | Theorems.hex_09.hex_5b.Thm_Kyprianou_Ch10_Grey_canonical_population_horizon_laws
-- name    : Kyprianou.Ch10.Grey.canonical_population_horizon_laws
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:48:57.098384+00:00
-- url     : https://prove2.me/theorems/095b72d6-1e87-566e-9eca-ff3054d54e61
-- title:
--   The canonical population law agrees on every entire finite horizon
-- statement:
--   Finite-dimensional consistency gives a single canonical product law. On any bounded time interval, uniqueness from finite-dimensional marginals identifies the restriction with the actual finite-horizon population law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.Projective

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.canonical_population_horizon_laws {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (Q : Time → Measure Ω) (hprob : ∀ t, IsProbabilityMeasure (Q t))
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A) :
    ∃ ν : Measure (Time → Mass), IsProbabilityMeasure ν ∧
      ∀ t : Time, ν.map (fun p => fun s : Iic t => p s) =
        (Q t).map (fun w => fun s : Iic t => Y.process s.1 w) := by sorry
