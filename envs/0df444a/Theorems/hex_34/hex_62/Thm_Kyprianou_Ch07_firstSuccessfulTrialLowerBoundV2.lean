-- Prove2me | Theorems.hex_34.hex_62.Thm_Kyprianou_Ch07_firstSuccessfulTrialLowerBoundV2
-- name    : Kyprianou.Ch07.firstSuccessfulTrialLowerBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:42:38.790271+00:00
-- url     : https://prove2.me/theorems/34623b27-d4d7-56b7-8a99-02bf40d255f3
-- title:
--   Disjoint first trials give a uniform success lower bound
-- statement:
--   For countably many disjoint measurable first-trial events and success tests with a common conditional probability, summing the exact intersection probabilities yields a lower bound for any event that contains all successful trials.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.firstSuccessfulTrialLowerBoundV2
    {Ω J : Type} [MeasurableSpace Ω] [Countable J]
    (μ : Measure Ω) (A B : J → Set Ω) (G : Set Ω) (p : ENNReal)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hcond : ∀ i, μ (A i ∩ B i) = p * μ (A i))
    (hinc : ∀ i, A i ∩ B i ⊆ G) : p * μ (⋃ i, A i) ≤ μ G := by
  sorry
