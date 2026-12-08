-- Prove2me | Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
-- name    : LoeffenRenaud2010.Bridges.positive_exponent_not_antitone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:45.477385+00:00
-- url     : https://prove2.me/theorems/3ec71392-1577-58fe-add6-02d86e61a6d1
-- title:
--   A positive Laplace exponent rules out almost surely antitone paths
-- statement:
--   An antitone path starting from zero has nonpositive one-unit increment. Its positive exponential moment cannot exceed one.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_exponent_not_antitone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hψ : 0 < X.ψ θ) :
    ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X.X t w) := by
  sorry
