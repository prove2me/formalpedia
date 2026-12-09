-- Prove2me | Theorems.hex_29.hex_8e.Thm_Noba2021_Bridges_drawdownDiscountAtZeroFromLowerRegularity
-- name    : Noba2021.Bridges.drawdownDiscountAtZeroFromLowerRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:42.910764+00:00
-- url     : https://prove2.me/theorems/298e3b05-fdad-54c9-bbe1-16ca061b1382
-- title:
--   Downward regularity gives unit drawdown discount as the width shrinks to zero
-- statement:
--   A strict negative visit at arbitrarily small times produces every sufficiently small positive drawdown.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownDiscountAtZeroFromLowerRegularity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (hB : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) : Tendsto (nu M q) (𝓝[>]0) (𝓝 1) := by sorry
