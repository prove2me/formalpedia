-- Prove2me | Theorems.hex_2e.hex_ce.Thm_Noba2021_Bridges_cashExhaustion
-- name    : Noba2021.Bridges.cashExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:10:31.25585+00:00
-- url     : https://prove2.me/theorems/2ecee07b-8c63-5d6e-bd19-20b8f8216d8d
-- title:
--   Monotone exhaustion of expected discounted cash
-- statement:
--   Discounted expected regulator cash over integer horizons tends to its perpetual value.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashExhaustion {Ω : Type} [MeasurableSpace Ω]
    (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ),
        ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => A s ω)) ∂P)
      atTop (𝓝 (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P)) := by sorry
