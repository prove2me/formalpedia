-- Prove2me | Theorems.hex_05.hex_b5.Thm_LoeffenRenaud2010_Bridges_actual_lipschitz_generator_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_lipschitz_generator_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:02:53.278476+00:00
-- url     : https://prove2.me/theorems/05b58024-c2d1-5208-ad90-62d5838b2bd0
-- title:
--   Locally Lipschitz slopes give integrable Lévy generator residuals
-- statement:
--   Bound small compensated jumps quadratically by the secant estimate and use the finite mean for the tail with affine growth.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_lipschitz_generator_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (f : ℝ → ℝ)
    (hf : Measurable f) (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative f) (x : ℝ) (hx : 0 < x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGrow : ∀ u ≤ x, |f u| ≤ A+B*|u|) :
    X.GeneratorIntegrable f x := by
  sorry
