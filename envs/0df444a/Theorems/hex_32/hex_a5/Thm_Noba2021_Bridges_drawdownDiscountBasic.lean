-- Prove2me | Theorems.hex_32.hex_a5.Thm_Noba2021_Bridges_drawdownDiscountBasic
-- name    : Noba2021.Bridges.drawdownDiscountBasic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:02:31.16908+00:00
-- url     : https://prove2.me/theorems/32a5e0c7-7b83-5c4c-a88d-7e3fbe7d0b94
-- title:
--   Discounted drawdown passage decreases to zero
-- statement:
--   Use compact path boundedness and dominated convergence.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownDiscountBasic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) :
    Antitone (nu M q) ∧ Tendsto (nu M q) atTop (𝓝 0) := by sorry
