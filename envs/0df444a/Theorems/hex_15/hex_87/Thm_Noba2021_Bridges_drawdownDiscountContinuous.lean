-- Prove2me | Theorems.hex_15.hex_87.Thm_Noba2021_Bridges_drawdownDiscountContinuous
-- name    : Noba2021.Bridges.drawdownDiscountContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:36:30.57378+00:00
-- url     : https://prove2.me/theorems/15870fcd-35e2-54c0-b1fe-1f8fba2a1d17
-- title:
--   Continuous discounted drawdown passage
-- statement:
--   Apply dominated convergence to the continuous passage levels.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d3.hex_83.Thm_Noba2021_Bridges_adaptedDrawdownRegularVersion
import Theorems.hex_03.hex_04.Thm_Noba2021_Bridges_drawdownPassageContinuous
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.drawdownDiscountContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q : ℝ) (hq : 0 < q) (hB : ¬ BV M) : Continuous (nu M q) := by sorry
