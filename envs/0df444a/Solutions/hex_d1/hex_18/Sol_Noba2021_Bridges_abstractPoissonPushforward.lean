-- Prove2me | solution 1 for Noba2021.Bridges.abstractPoissonPushforward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:45.795561+00:00
-- url     : https://prove2.me/submissions/17d85e7d-f1ae-48c5-a8e1-c2c94c935a77

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω E Z : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Measure E) (N : Ω → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (f : E → Z) (hf : Measurable f) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      (m.map f) (fun ω => (N ω).map f) := by
  obtain ⟨⟨hm,hi,hp,hInf,hI⟩,hcount⟩ := hN
  have he (A : Set Z) (hA : MeasurableSet A) (ω : Ω) :
      (N ω).map f A=N ω (f ⁻¹' A) := Measure.map_apply hf hA
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro A hA
    simpa only [he A hA] using hm (f ⁻¹' A) (hf hA)
  · intro A hA hh
    rw [Measure.map_apply hf hA] at hh
    simpa only [he A hA] using hi (f ⁻¹' A) (hf hA) hh
  · intro A hA hh
    rw [Measure.map_apply hf hA] at hh ⊢
    simpa only [he A hA] using hp (f ⁻¹' A) (hf hA) hh
  · intro A hA hh
    rw [Measure.map_apply hf hA] at hh
    simpa only [he A hA] using hInf (f ⁻¹' A) (hf hA) hh
  · intro I hI' A hA hD
    have H := hI (fun i => f ⁻¹' A i) (fun i => hf (hA i))
      (fun i j hij => (hD hij).preimage f)
    have hEq : (fun i ω => (N ω).map f (A i))=(fun i ω => N ω (f ⁻¹' A i)) :=
      funext (fun i => funext (he (A i) (hA i)))
    rw [hEq]
    exact H
  · filter_upwards [hcount] with ω ho
    intro A hA
    rw [he A hA]
    exact ho _ (hf hA)
