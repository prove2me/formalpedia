-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.lemma_A6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:18.488387+00:00
-- url     : https://prove2.me/submissions/0bc7962c-28f4-4574-a955-edeac8c271d6

import Mathlib
import Definitions.hex_a1.hex_03.Def_ESAxioms_Characterization_Setting

open MeasureTheory ProbabilityTheory

open ESAxioms
open ESAxioms.Characterization

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ → ℝ) (X : Ω → ℝ) (hX : Measurable X)
    (A : Set Ω) :
    (Monotone f → IsPTailEvent P p X A → IsPTailEvent P p (fun ω => f (X ω)) A) ∧
      (StrictMono f → IsPTailEvent P p (fun ω => f (X ω)) A → IsPTailEvent P p X A) := by
        refine ⟨fun hf h => ?_, fun hf h => ?_⟩
        · obtain ⟨⟨hA, h0, h1, hae⟩, hPA⟩ := h
          refine ⟨⟨hA, h0, h1, ?_⟩, hPA⟩
          filter_upwards [hae] with z hz h1 h2
          exact hf (hz h1 h2)
        · obtain ⟨⟨hA, h0, h1, hae⟩, hPA⟩ := h
          refine ⟨⟨hA, h0, h1, ?_⟩, hPA⟩
          filter_upwards [hae] with z hz h1 h2
          exact hf.le_iff_le.mp (hz h1 h2)
