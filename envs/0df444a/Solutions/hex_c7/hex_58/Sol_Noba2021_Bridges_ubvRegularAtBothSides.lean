-- Prove2me | solution 1 for Noba2021.Bridges.ubvRegularAtBothSides
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:29.806901+00:00
-- url     : https://prove2.me/submissions/a5b3a724-5ac1-4c0f-8026-488341125a19

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_20.hex_ce.Thm_Noba2021_Bridges_negatedRealLevyProcess
import Theorems.hex_67.hex_7c.Thm_Noba2021_Bridges_negatedLevyTriplet
import Theorems.hex_f5.hex_0b.Thm_Noba2021_Bridges_boundedAtomDeficitImpliesBV
import Theorems.hex_83.hex_56.Thm_Noba2021_Bridges_compoundPoissonProbabilityNonzeroBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hB : ¬ BV M) :
    IsRegularFor P M.X 0 (Ioi 0) ∧ IsRegularFor P (fun t ω => -M.X t ω) 0 (Ioi 0) := by
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := -M.X t ω
  let N (z : ℝ) : ℝ := -z
  have hNC : ¬ IsCompoundPoissonProcess P M.X := by
    intro h
    obtain ⟨B,hb⟩ := Noba2021.Bridges.compoundPoissonProbabilityNonzeroBound P M.X h
    exact hB (Noba2021.Bridges.boundedAtomDeficitImpliesBV M B hb)
  have hZC : ¬ IsCompoundPoissonProcess P Z := by
    intro h
    obtain ⟨B,hb⟩ := Noba2021.Bridges.compoundPoissonProbabilityNonzeroBound P Z h
    have H (t : ℝ≥0) : {ω | Z t ω ≠ 0} = {ω | M.X t ω ≠ 0} := by
      ext ω; simp [Z]
    simp_rw [H] at hb
    exact hB (Noba2021.Bridges.boundedAtomDeficitImpliesBV M B hb)
  have hZB : ¬ (M.σ2 = 0 ∧
      (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂(M.ν.map N)) < ⊤) := by
    intro h
    apply hB
    refine ⟨h.1,?_⟩
    have hh := h.2
    rw [Measure.restrict_map_of_aemeasurable (show Measurable N from measurable_neg).aemeasurable
      (measurableSet_lt measurable_abs measurable_const),lintegral_map measurable_abs.ennreal_ofReal measurable_neg] at hh
    simpa [N] using hh
  have hX := Noba2021.Bridges.realLevyLawAdapter M
  have hZ := Noba2021.Bridges.negatedRealLevyProcess P M.X hX
  have hZν := Noba2021.Bridges.negatedLevyTriplet P M.X M.γ M.σ2 M.ν M.triplet
  have H := positiveHalfLineRegularityClassification P M.X M.γ
    (M.γ - ∫ x in {x : ℝ | |x| < 1}, x ∂M.ν)
    M.σ2 M.ν hX M.triplet (fun _ => rfl) hNC
  have H' := positiveHalfLineRegularityClassification P Z (-M.γ)
    (-M.γ - ∫ x in {x : ℝ | |x| < 1}, x ∂(M.ν.map N))
    M.σ2 (M.ν.map N) hZ hZν (fun _ => rfl) hZC
  exact ⟨H.1.mpr (H.2.mpr (Or.inl hB)),H'.1.mpr (H'.2.mpr (Or.inl hZB))⟩
