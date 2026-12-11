-- Prove2me | solution 1 for Mata2024.Bridges.completedObservationRealVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:23.062096+00:00
-- url     : https://prove2.me/submissions/09c5af59-6e67-42ec-bc67-287092f6905a

import Theorems.hex_dd.hex_08.Thm_Mata2024_Bridges_completedObservationENNRealVersion
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (f : Ω → ℝ)
    (hf : Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] f) :
    ∃ g : U → ℝ, Measurable g ∧ f =ᵐ[P] fun ω => g (X ω) := by
  obtain ⟨g,hg,hge⟩ := Mata2024.Bridges.completedObservationENNRealVersion P X
    (fun ω => ENNReal.ofReal (f ω)) (ENNReal.measurable_ofReal.comp hf)
  obtain ⟨h,hh,hhe⟩ := Mata2024.Bridges.completedObservationENNRealVersion P X
    (fun ω => ENNReal.ofReal (-f ω)) (ENNReal.measurable_ofReal.comp hf.neg)
  refine ⟨fun u => (g u).toReal-(h u).toReal,hg.ennreal_toReal.sub hh.ennreal_toReal,?_⟩
  filter_upwards [hge,hhe] with ω ho hp
  change f ω = (g (X ω)).toReal-(h (X ω)).toReal
  rw [← ho,← hp,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
  by_cases hn : 0 ≤ f ω
  · rw [max_eq_left hn,max_eq_right (neg_nonpos.mpr hn),sub_zero]
  · have hh : f ω ≤ 0 := (lt_of_not_ge hn).le
    rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),zero_sub,neg_neg]
