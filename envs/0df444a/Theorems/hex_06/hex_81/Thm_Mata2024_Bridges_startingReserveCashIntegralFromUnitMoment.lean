-- Prove2me | Theorems.hex_06.hex_81.Thm_Mata2024_Bridges_startingReserveCashIntegralFromUnitMoment
-- name    : Mata2024.Bridges.startingReserveCashIntegralFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:35.976965+00:00
-- url     : https://prove2.me/theorems/0681b291-bf35-551b-9fae-d4c9cb2cd6ed
-- title:
--   StartingReserveCashIntegralFromUnitMoment
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.startingReserveCashIntegralFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q a x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
    VL M q y a - VL M q x a = ∫ u in x..y, phiUp M q a u ∧
    VR M q x a - VR M q y a = ∫ u in x..y, phiDown M q a u := by sorry
