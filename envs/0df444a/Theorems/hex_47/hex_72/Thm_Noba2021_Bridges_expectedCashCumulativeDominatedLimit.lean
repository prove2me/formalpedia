-- Prove2me | Theorems.hex_47.hex_72.Thm_Noba2021_Bridges_expectedCashCumulativeDominatedLimit
-- name    : Noba2021.Bridges.expectedCashCumulativeDominatedLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:50:27.889598+00:00
-- url     : https://prove2.me/theorems/4772e32f-c3a8-5baf-80f7-b4dcc21f31d6
-- title:
--   Expected discounted cash converges under a finite dominating policy
-- statement:
--   Dominated convergence first in time and then in probability gives convergence of expected cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_b2.hex_fe.Thm_Noba2021_Bridges_cashCumulativeDominatedLimit
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedCashCumulativeDominatedLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (An : ℕ → ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (A t)) (hM : ∀ n t, Measurable (An n t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hAn : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => An n t ω) ∧ 0 ≤ An n 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => An n s ω) (Ici t) t)
    (hC : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => An n t ω) atTop (𝓝 (A t ω)) ∧ ∀ n, An n t ω ≤ A t ω)
    (q : ℝ) (hq : 0 < q)
    (hF : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤) :
    Tendsto (fun n => ∫⁻ ω, discountedIntegral q (fun t => An n t ω) ∂P) atTop
      (𝓝 (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P)) := by sorry
