-- Prove2me | Theorems.hex_32.hex_77.Thm_Noba2021_Bridges_scaledBVLawMoment
-- name    : Noba2021.Bridges.scaledBVLawMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:15:17.233495+00:00
-- url     : https://prove2.me/theorems/3277be42-c2d0-520f-ad0a-f11523d09740
-- title:
--   Uniform first moment of scaled bounded-variation increments
-- statement:
--   The rescaled characteristic deficit is uniformly bounded in terms of the full jump moment and imaginary coefficient.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_d3.hex_25.Thm_Noba2021_Bridges_cosineProbabilityQuantitative
import Theorems.hex_a5.hex_e3.Thm_Noba2021_Bridges_cosineScaledLevyKernel
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.scaledBVLawMoment (ν : Measure ℝ) [SFinite ν]
    (hν : (∫⁻ z, ENNReal.ofReal |z| ∂ν) < ⊤) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (Ψ : ℝ → ℂ), 0 < r →
      (∀ ξ, charFun μ ξ = Complex.exp (Ψ ξ)) →
      (∀ ξ, Integrable (fun z : ℝ => 1-Real.cos (ξ*(z/r))) ν ∧
        -(Ψ ξ).re = r * ∫ z, (1-Real.cos (ξ*(z/r))) ∂ν) →
      (∀ ξ, |(Ψ ξ).im| ≤ B*|ξ|) →
      (∫⁻ z, ENNReal.ofReal |z| ∂μ) ≤ C := by sorry
