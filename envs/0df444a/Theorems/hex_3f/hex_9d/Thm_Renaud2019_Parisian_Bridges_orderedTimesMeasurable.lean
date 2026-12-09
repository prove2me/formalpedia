-- Prove2me | Theorems.hex_3f.hex_9d.Thm_Renaud2019_Parisian_Bridges_orderedTimesMeasurable
-- name    : Renaud2019.Parisian.Bridges.orderedTimesMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:15:17.214301+00:00
-- url     : https://prove2.me/theorems/3f9d0ade-d23b-5147-9891-28a23fd78513
-- title:
--   Measurability of ordered point times
-- statement:
--   The nth time is below a threshold exactly when a countable search finds n+1 distinct active points below that threshold.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice

open MeasureTheory Set
open scoped NNReal

theorem Renaud2019.Parisian.Bridges.orderedTimesMeasurable {Ξ : Type*} [MeasurableSpace Ξ]
    (X T : ℕ → Ξ → ℝ≥0) (A : ℕ → Set Ξ)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i))
    (hT : ∀ η, StrictMono (fun n => T n η))
    (hR : ∀ η, range (fun n => T n η) = {s | ∃ i, η ∈ A i ∧ X i η = s}) :
    ∀ n, Measurable (T n) := by sorry
