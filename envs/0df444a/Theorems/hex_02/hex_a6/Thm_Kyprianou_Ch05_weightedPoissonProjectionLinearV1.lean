-- Prove2me | Theorems.hex_02.hex_a6.Thm_Kyprianou_Ch05_weightedPoissonProjectionLinearV1
-- name    : Kyprianou.Ch05.weightedPoissonProjectionLinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:30:17.471284+00:00
-- url     : https://prove2.me/theorems/02a6419a-ec44-5530-8d54-19b282123d09
-- title:
--   Linear projection of positive weighted Poisson strip integrals
-- statement:
--   On a common time strip with nonnegative weights and finite integrals, integration of any nonnegative linear combination of weights equals that linear combination of the two integrals.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate Poisson marginal identification.

import Theorems.hex_a9.hex_ab.Thm_Kyprianou_Ch05_weightedIntegralLinearV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedPoissonProjectionLinearV1
    {E : Type} [MeasurableSpace E] (μ : Measure (ℝ × E))
    (R : Set ℝ) (hR : MeasurableSet R)
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (hqpos : ∀ᵐ z ∂μ.restrict (R ×ˢ univ), 0 ≤ q z.2)
    (hrpos : ∀ᵐ z ∂μ.restrict (R ×ˢ univ), 0 ≤ r z.2)
    (hqfin : (∫⁻ z in R ×ˢ {y | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ) < ⊤)
    (hrfin : (∫⁻ z in R ×ˢ {y | 0 < r y}, ENNReal.ofReal (r z.2) ∂μ) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ z in R ×ˢ {y | 0 < a*q y+b*r y},
      ENNReal.ofReal (a*q z.2+b*r z.2) ∂μ).toReal =
      a*(∫⁻ z in R ×ˢ {y | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ).toReal +
      b*(∫⁻ z in R ×ˢ {y | 0 < r y}, ENNReal.ofReal (r z.2) ∂μ).toReal := by sorry
