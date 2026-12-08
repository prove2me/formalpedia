-- Prove2me | Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
-- name    : LoeffenRenaud2010.Bridges.canonical_real_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:19.236409+00:00
-- url     : https://prove2.me/theorems/141ad8bc-3953-5741-b226-f989ea94db88
-- title:
--   The original Lévy law transfers to a small real path space
-- statement:
--   Take the exact range of the path map with induced coordinate sigma algebra and natural filtration. Map the original measure, retaining the triplet, increments and each coordinate.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.canonical_real_path_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (Z : Type) (mZ : MeasurableSpace Z),
      letI : MeasurableSpace Z := mZ
      ∃ (κ : Ω → Z) (_ : Measurable κ) (G : Filtration ℝ≥0 mZ)
        (Y : SpectrallyNegativeLevy (P.map κ) G),
        (∀ t w, Y.X t (κ w) = X.X t w) ∧
        Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν := by
  sorry
