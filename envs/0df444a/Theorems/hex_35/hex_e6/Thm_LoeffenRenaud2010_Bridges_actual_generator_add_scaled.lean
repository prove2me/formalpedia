-- Prove2me | Theorems.hex_35.hex_e6.Thm_LoeffenRenaud2010_Bridges_actual_generator_add_scaled
-- name    : LoeffenRenaud2010.Bridges.actual_generator_add_scaled
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:40:29.410863+00:00
-- url     : https://prove2.me/theorems/35e69fe7-b192-5b68-a0e1-ca816028accb
-- title:
--   Linear combinations of regular functions preserve the exact Lévy generator
-- statement:
--   Use first derivative linearity, and either second derivative linearity or a zero Gaussian coefficient. The jump terms combine linearly under integrability.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_add_scaled {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (c x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hGauss : X.σ = 0 ∨ (ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 2 g x))
    (hfI : X.GeneratorIntegrable f x) (hgI : X.GeneratorIntegrable g x) :
    X.GeneratorIntegrable (fun y => f y+c*g y) x ∧
    X.generator (fun y => f y+c*g y) x = X.generator f x+c*X.generator g x := by
  sorry
