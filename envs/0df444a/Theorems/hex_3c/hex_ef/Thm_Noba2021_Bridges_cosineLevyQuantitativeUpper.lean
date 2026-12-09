-- Prove2me | Theorems.hex_3c.hex_ef.Thm_Noba2021_Bridges_cosineLevyQuantitativeUpper
-- name    : Noba2021.Bridges.cosineLevyQuantitativeUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:30:06.303261+00:00
-- url     : https://prove2.me/theorems/3cef6837-69d9-55c8-a506-aa4a0e75e83c
-- title:
--   Quantitative mixed Lévy kernel bound
-- statement:
--   The small quadratic moment and large absolute moment bound the truncated Fourier transform.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineLevyQuantitativeUpper (μ : Measure ℝ) (hν : IsLevyMeasure μ) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) ≤
      ENNReal.ofReal (5/2)*(∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂μ) +
        (∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂μ) := by sorry
