-- Prove2me | Theorems.hex_21.hex_7b.Thm_KLP2012_Bridges_finiteOriginDerivativeAllDiscounts
-- name    : KLP2012.Bridges.finiteOriginDerivativeAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:20:16.23677+00:00
-- url     : https://prove2.me/theorems/217b4bdf-927d-574b-b74c-12a01f2ee4a0
-- title:
--   Finite-jump scale derivative at the origin for all nonnegative discounts
-- statement:
--   When there is no Gaussian part and finite negative jump intensity, the right scale derivative is the intensity plus discount divided by the squared positive drift.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.finiteOriginDerivativeAllDiscounts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q)/(X.drift^2)))) := by sorry
