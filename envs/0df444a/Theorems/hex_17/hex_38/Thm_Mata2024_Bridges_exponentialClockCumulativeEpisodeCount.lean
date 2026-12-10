-- Prove2me | Theorems.hex_17.hex_38.Thm_Mata2024_Bridges_exponentialClockCumulativeEpisodeCount
-- name    : Mata2024.Bridges.exponentialClockCumulativeEpisodeCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:45:53.598415+00:00
-- url     : https://prove2.me/theorems/1738f79e-c518-541a-bbb6-eaf33d4e78dc
-- title:
--   exponentialClockCumulativeEpisodeCount
-- statement:
--   At an exponential horizon, every cumulative event indicator has the corresponding discounted mean.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.exponentialClockCumulativeEpisodeCount {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q) (A : ℕ→Ω→ℝ≥0∞) (hmA : ∀ n,Measurable (A n)) :
    let G (z : Ω×ℝ) := ∑' n, if A n z.1 ≤ (z.2.toNNReal:ℝ≥0∞) then (1:ℝ≥0∞) else 0
    Measurable G ∧ (∫⁻ z,G z ∂P.prod (expMeasure q)) =
      ∑' n,∫⁻ ω,ENNReal.ofReal (disc q (A n ω)) ∂P := by sorry
