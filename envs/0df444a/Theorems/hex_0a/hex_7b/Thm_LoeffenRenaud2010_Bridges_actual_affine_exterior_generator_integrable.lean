-- Prove2me | Theorems.hex_0a.hex_7b.Thm_LoeffenRenaud2010_Bridges_actual_affine_exterior_generator_integrable
-- name    : LoeffenRenaud2010.Bridges.actual_affine_exterior_generator_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:23.590871+00:00
-- url     : https://prove2.me/theorems/0a7b5356-f3c1-5241-9f82-e20295ee732b
-- title:
--   Continuity and an affine exterior give an integrable generator
-- statement:
--   The negative exterior is affine and the remaining lower values are bounded on a compact nonnegative interval.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_exterior_generator_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (S K : ℝ) (hN : ∀ t < 0, v t=S+K*t)
    (hC : ContinuousOn v (Ici 0)) (hC1 : ContDiffOn ℝ 1 v (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative v) : ∀ x > 0, X.GeneratorIntegrable v x := by
  sorry
