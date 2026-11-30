-- Prove2me | Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
-- name    : Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:15:23.592345+00:00
-- url     : https://prove2.me/theorems/061499e9-7aa3-55c1-9c13-33a8af54eed1
-- title:
--   finiteCylindersImplyPathIndependence
-- statement:
--   Finite measurable rectangle independence extends to independence of the entire process from an external random variable.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory MeasurableSpace Set

theorem Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence
    {Ω I E H : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → E) (T : Ω → H)
    (hX : ∀ i, Measurable (X i)) (hT : Measurable T)
    (hrect : ∀ (k : Nat) (times : Fin k → I) (A : Fin k → Set E) (B : Set H),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | T w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | T w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    IndepFun T (fun w i => X i w) P := by
  sorry
