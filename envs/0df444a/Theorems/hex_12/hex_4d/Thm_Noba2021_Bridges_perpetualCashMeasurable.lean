-- Prove2me | Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
-- name    : Noba2021.Bridges.perpetualCashMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:40:03.81252+00:00
-- url     : https://prove2.me/theorems/124d0128-94e3-5c0e-b749-363168d60c0d
-- title:
--   Almost-sure measurability of perpetual regulator cash
-- statement:
--   Measurable bounded horizons exhaust the perpetual Stieltjes integral.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.perpetualCashMeasurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) :
    AEMeasurable (fun ω => discountedIntegral q (fun t => A t ω)) P := by sorry
