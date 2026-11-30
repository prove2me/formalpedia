-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilitySandwichOfIntersectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:47:16.053916+00:00
-- url     : https://prove2.me/submissions/70a7b62d-549d-4197-b085-37f29aef3ead

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The probability of an event lies between its intersection with a second null-measurable event and that intersection plus the complement probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : Set Omega) (hB : NullMeasurableSet B P) (a b : ℝ)
    (hBmass : P B = ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAB : P (A ∩ B) = ENNReal.ofReal (a*b)) :
    a*b ≤ (P A).toReal ∧ (P A).toReal ≤ a*b+1-b := by
  have hle := measure_mono (μ := P) (inter_subset_left : A ∩ B ⊆ A)
  have hle' := ENNReal.toReal_mono (measure_ne_top P _) hle
  rw [hAB,ENNReal.toReal_ofReal (mul_nonneg ha hb)] at hle'
  refine ⟨hle',?_⟩
  obtain ⟨B',hsub,hm,he⟩ := hB.exists_measurable_subset_ae_eq
  have hB' : P B' = P B := measure_congr he
  have hAB' : P (A ∩ B') = P (A ∩ B) := by
    apply measure_congr
    filter_upwards [he] with w hw
    apply propext
    exact and_congr Iff.rfl (Iff.of_eq hw)
  have hcover : A ⊆ (A ∩ B') ∪ B'ᶜ := by
    intro w hw
    by_cases h : w ∈ B'
    · exact Or.inl ⟨hw,h⟩
    · exact Or.inr h
  have h : P A ≤ P (A ∩ B') + P B'ᶜ :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hfin : P (A ∩ B') + P B'ᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,measure_ne_top P _⟩
  have hreal := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),hAB',hAB,
    ENNReal.toReal_ofReal (mul_nonneg ha hb)] at hreal
  have hc : (P B'ᶜ).toReal = 1-b := by
    rw [measure_compl hm (measure_ne_top P _),measure_univ,hB',hBmass]
    rw [ENNReal.toReal_sub_of_le (by
      rw [← hBmass,← measure_univ (μ := P)]
      exact measure_mono (subset_univ B)) ENNReal.one_ne_top,
      ENNReal.toReal_one,ENNReal.toReal_ofReal hb]
  rw [hc] at hreal
  linarith
