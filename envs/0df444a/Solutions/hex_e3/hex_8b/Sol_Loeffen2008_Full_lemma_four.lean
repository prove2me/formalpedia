-- Prove2me | solution 1 for Loeffen2008.Full.lemma_four
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T23:19:35.599056+00:00
-- url     : https://prove2.me/submissions/e2600437-ff03-42dc-bd9c-d05a7f40fa29

import Theorems.hex_d5.hex_d2.Thm_Loeffen2008_Bridges_verificationUpperBV
import Theorems.hex_db.hex_db.Thm_Loeffen2008_Bridges_verificationUpperUBV
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (D : ℝ → ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (hadm : ∀ x : ℝ, 0 ≤ x → IsAdmissible X x (D x))
    (hvalue : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x ∧
      dividendValue X q x (D x) = ENNReal.ofReal (v x))
    (hzero : ∀ x < (0 : ℝ), v x = 0)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hreg2 : ¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0))
    (hHJB : ∀ x > (0 : ℝ), X.GeneratorIntegrable v x ∧
      max (X.generator v x - q * v x) (1 - deriv v x) ≤ 0) :
    ∀ x : ℝ, valueFunction X q x = ENNReal.ofReal (v x) := by
  classical
  intro x
  by_cases hx : 0 ≤ x
  · have hb : ∀ D' : ℝ≥0 → Ω → ℝ, IsAdmissible X x D' →
      dividendValue X q x D' ≤ ENNReal.ofReal (v x) := by
      intro D' hD'
      by_cases hBV : X.BoundedVariation
      · exact Loeffen2008.Bridges.verificationUpperBV X hX hcomplete hBV q hq v
          (hvalue 0 le_rfl).1 hzero hcont hreg hHJB x hx D' hD'
      · exact Loeffen2008.Bridges.verificationUpperUBV X hX hcomplete hBV q hq v
          (hvalue 0 le_rfl).1 hzero hcont (hreg2 hBV) hHJB x hx D' hD'
    apply le_antisymm
    · unfold valueFunction
      exact iSup_le (fun D' => iSup_le (hb D'))
    · rw [← (hvalue x hx).2]
      unfold valueFunction
      exact le_iSup_of_le (D x) (le_iSup_of_le (hadm x hx) le_rfl)
  · have hx' : x < 0 := lt_of_not_ge hx
    letI : IsProbabilityMeasure P := X.isProbability
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have himposs : ∀ D' : ℝ≥0 → Ω → ℝ, ¬ IsAdmissible X x D' := by
      intro D' hD'
      have hl : D' 0 ω ≤ rightLimit D' 0 ω := by
        haveI : Nonempty (Ioi (0 : ℝ≥0)) := ⟨⟨1, by norm_num⟩⟩
        unfold rightLimit
        exact le_ciInf (fun s => hD'.1.2.1 ω s.property.le)
      have hi := hD'.2 ω 0 (Or.inl rfl)
      rw [riskProcess, X.X_zero ω, hD'.1.1 ω, add_zero, sub_zero, sub_zero] at hi
      have hd0 := hD'.1.1 ω
      linarith
    rw [hzero x hx', ENNReal.ofReal_zero]
    unfold valueFunction
    simp [himposs]
