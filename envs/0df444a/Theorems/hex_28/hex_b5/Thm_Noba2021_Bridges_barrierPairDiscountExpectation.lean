-- Prove2me | Theorems.hex_28.hex_b5.Thm_Noba2021_Bridges_barrierPairDiscountExpectation
-- name    : Noba2021.Bridges.barrierPairDiscountExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:29:21.432616+00:00
-- url     : https://prove2.me/theorems/28b5ab8a-11e4-5ae5-b254-e82b537c345a
-- title:
--   Expected double-barrier cash sandwich
-- statement:
--   Integrate paired sample-path exit payoff bounds for both regulators.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Theorems.hex_59.hex_e6.Thm_Noba2021_Bridges_expectedDiscountedDifference
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_1e.hex_13.Thm_Noba2021_Bridges_barrierPairDiscountPath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierPairDiscountExpectation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    ((y-x)*phiUp M q a x ≤ VL M q y a - VL M q x a ∧
     VL M q y a - VL M q x a ≤ (y-x)*phiUp M q a y) ∧
    ((y-x)*phiDown M q a y ≤ VR M q x a - VR M q y a ∧
     VR M q x a - VR M q y a ≤ (y-x)*phiDown M q a x) := by sorry
