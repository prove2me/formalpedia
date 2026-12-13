-- Prove2me | Theorems.hex_1e.hex_d5.Thm_RefractedLevy2010_Bridges_completeRightFiltration
-- name    : RefractedLevy2010.Bridges.completeRightFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:48:27.358133+00:00
-- url     : https://prove2.me/theorems/1ed59868-3ea1-571f-a316-6132fc460de1
-- title:
--   Complete right-continuous augmentation preserves the exact Lévy model
-- statement:
--   Complete each past sigma-algebra in the ambient measure, then right-continuously augment it. Independence and the Lévy triplet transfer without changing any sample path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.completeRightFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hC : ∀ A : Set Ω, P A = 0 → MeasurableSet A) :
    ∃ (𝓖 : Filtration ℝ≥0 mΩ) (_ : 𝓖.IsRightContinuous)
      (Y : SpectrallyNegativeLevy P 𝓖), 𝓕 ≤ 𝓖 ∧
      (∀ A : Set Ω, P A = 0 → MeasurableSet[𝓖 0] A) ∧
      Y.X = X.X ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.ψ = X.ψ ∧ Y.drift = X.drift  := by sorry
