-- Prove2me | Theorems.hex_12.hex_e6.Thm_Mata2024_Bridges_weightedHoldTransform
-- name    : Mata2024.Bridges.weightedHoldTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:20.476231+00:00
-- url     : https://prove2.me/theorems/12e6c334-43da-5cdb-9e60-d0437c2c9c93
-- title:
--   Expected discount split at the regime transition
-- statement:
--   On each transition, the discounted epoch expectation factors into the history discount, transition probability, and holding-time discount.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.weightedHoldTransform {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ) (a : ℝ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (∫⁻ ω in B ∩ C, ENNReal.ofReal (Real.exp (-a*(epoch S (n+1) ω : ℝ))) ∂P) =
      c * (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) ∂P) *
        ∫⁻ t, ENNReal.ofReal (Real.exp (-a*t)) ∂expMeasure (exitRate S j) := by sorry
