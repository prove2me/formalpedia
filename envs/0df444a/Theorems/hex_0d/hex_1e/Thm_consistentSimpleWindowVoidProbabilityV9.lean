-- Prove2me | Theorems.hex_0d.hex_1e.Thm_consistentSimpleWindowVoidProbabilityV9
-- name    : consistentSimpleWindowVoidProbabilityV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:26:44.386836+00:00
-- url     : https://prove2.me/theorems/0d1e1e7b-7818-5fa0-a209-6d7425539619
-- title:
--   Void probabilities are exponential for consistent finite excursion windows
-- statement:
--   For a consistent family of normalized excursion-window laws that factor over adjacent windows, the probability of seeing no mark from a locally finite mark class is exponential in the window length.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_36.hex_a4.Thm_Kyprianou_Ch06_WorkerC_monotoneMultiplicativeSurvivalExp
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem consistentSimpleWindowVoidProbabilityV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (Q : NNReal → Measure Ω) (hQ : ∀ t, IsProbabilityMeasure (Q t))
    (N : Ω → Measure (NNReal × E)) (hN : Measurable N)
    (B : Set E) (hB : MeasurableSet B)
    (hFin : ∀ᵐ w ∂Q 1, ∃ A : Set (NNReal × E), (∀ a ∈ A, 0 < a.1) ∧
      N w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      {a ∈ A | a.1 ≤ 1 ∧ a.2 ∈ B}.Finite) :
    let R : Set (NNReal × E) := {a | a.2 ∈ B}
    let pre (t : NNReal) (w : Ω) := (N w).restrict {a : NNReal × E | a.1 ≤ t}
    let next (s u : NNReal) (w : Ω) := (((N w).restrict {a : NNReal × E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : NNReal × E | a.1 ≤ u}
    (∀ s u : NNReal, Measure.map (pre s) (Q (s+u)) = Measure.map (pre s) (Q s)) →
    (∀ s u : NNReal, Measure.map (fun w => (pre s w,next s u w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u))) →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : NNReal,
      Q t {w | pre t w R = 0} = ENNReal.ofReal (Real.exp (-r * (t:ℝ))) := by sorry
