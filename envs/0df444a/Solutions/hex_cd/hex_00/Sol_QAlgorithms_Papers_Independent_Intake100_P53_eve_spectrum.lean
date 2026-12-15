-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.eve_spectrum
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:07:01.913142+00:00
-- url     : https://prove2.me/submissions/a18d635a-2e9b-4921-b793-24242ee793bc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53
import Theorems.hex_1b.hex_3f.Thm_QAlgorithms_Papers_Independent_Intake100_P53_mixture_spectrum_nonneg_sum
import Theorems.hex_fc.hex_a0.Thm_QAlgorithms_Papers_Independent_Intake100_P53_eve_spectrum_core

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39
open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (M : BinaryProductModel) :
    QAlgorithms.IsDensityMatrix (productMixture M) ∧
    (productMixture M).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (mixtureSpectrum M k : ℂ)) ∧
    (∀ k, 0 ≤ mixtureSpectrum M k) ∧ (∑ k, mixtureSpectrum M k) = 1 ∧
    QAlgorithms.vnEntropy (productMixture M) =
      -(∑ k : Fin 4, mixtureSpectrum M k * Real.logb 2 (mixtureSpectrum M k)) := by
  obtain ⟨hnonneg, hsum⟩ := mixture_spectrum_nonneg_sum M
  obtain ⟨hdensity, hcharpoly, hentropy⟩ := eve_spectrum_core M
  exact ⟨hdensity, hcharpoly, hnonneg, hsum, hentropy⟩

end
