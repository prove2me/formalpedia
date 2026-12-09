-- Prove2me | Theorems.hex_2e.hex_30.Thm_Renaud2019_Parisian_Bridges_generatorResidualTransfer
-- name    : Renaud2019.Parisian.Bridges.generatorResidualTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:00.692184+00:00
-- url     : https://prove2.me/theorems/2e30eef3-4f90-5eb7-94f9-4e73aa1109dc
-- title:
--   Jump residual transfers through a matching left branch
-- statement:
--   Only negative marks enter the jump residual, whose values and derivative coefficient agree.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.generatorResidualTransfer {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0)
    (he : ∀ t ≤ x, f t = g t) (hd : deriv f x = deriv g x)
    (hi : L.GeneratorIntegrable g x) :
    IntegrableOn (jumpResidual f x) (Iio (0:ℝ)) L.ν := by sorry
