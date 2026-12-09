-- Prove2me | Theorems.hex_04.hex_de.Thm_Noba2021_Bridges_vanishingSmallTimeMomentRate
-- name    : Noba2021.Bridges.vanishingSmallTimeMomentRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:32:21.940501+00:00
-- url     : https://prove2.me/theorems/04de1bc8-a877-5f94-aa98-307450d6f219
-- title:
--   Small-time absolute moment error rate tends to zero
-- statement:
--   After cancellation of the inverse square-root factor, the rate is a linear combination of time and its square root.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.vanishingSmallTimeMomentRate (C : ℝ) :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C*(t:ℝ))
      (𝓝 0) (𝓝 0) := by sorry
