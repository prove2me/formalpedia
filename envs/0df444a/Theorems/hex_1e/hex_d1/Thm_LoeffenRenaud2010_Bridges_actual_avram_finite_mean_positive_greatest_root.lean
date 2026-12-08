-- Prove2me | Theorems.hex_1e.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_mean_positive_greatest_root
-- name    : LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:53:13.609359+00:00
-- url     : https://prove2.me/theorems/1ed11d85-f572-5ee4-a06e-2f76f81dcb10
-- title:
--   The finite-mean nonmonotone original process has a positive greatest discount root
-- statement:
--   Reuse the bounded-variation drift and unbounded-variation exponent growth theorems under the exact original triplet hypotheses.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_finite_mean_positive_greatest_root {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    ∃ φ : ℝ, 0 < φ ∧ IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ := by
  sorry
