-- Prove2me | Theorems.hex_2d.hex_ad.Thm_Noba2021_Bridges_positiveJumpExponentSplit
-- name    : Noba2021.Bridges.positiveJumpExponentSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:03:16.558191+00:00
-- url     : https://prove2.me/theorems/2dadbdf0-8b44-54e1-850e-fe368b8dad61
-- title:
--   Finite positive Lévy jumps split off with their exact drift compensation
-- statement:
--   Split the measure at zero and separate the compound-Poisson jump exponent from the compensating drift.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveJumpExponentSplit (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (h0 : μ {0} = 0)
    (hF : μ (Ioi 0) < ⊤) (ξ : ℝ) :
    let g (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
    (∫ z, levyCompensatedIntegrand ξ z ∂μ) =
      (∫ z in Iio 0, levyCompensatedIntegrand ξ z ∂μ) +
        (∫ z in Ioi 0, Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1 ∂μ) -
        (ξ:ℂ)*Complex.I*(∫ z in Ioi 0, g z ∂μ) := by sorry
