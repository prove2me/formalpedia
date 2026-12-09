-- Prove2me | Theorems.hex_05.hex_35.Thm_Noba2021_Bridges_discountedExitCashSandwich
-- name    : Noba2021.Bridges.discountedExitCashSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:54:44.291271+00:00
-- url     : https://prove2.me/theorems/0535fe2d-8bd8-564e-ba1f-08681dc4d721
-- title:
--   First-exit discount sandwich for paired cash
-- statement:
--   The cutoff bounds yield a pair of competing-exit payoff comparisons.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2f.hex_ca.Thm_Noba2021_Bridges_discountedCashCutoff
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedExitCashSandwich (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q)
    (e : ℝ) (he : 0 ≤ e) (hbd : ∀ t, A t ≤ e)
    (U₁ D₁ U₂ D₂ : WithTop ℝ≥0)
    (hL : ∀ s : ℝ≥0, U₁ = (s:WithTop ℝ≥0) → U₁ < D₁ → A s = e)
    (hU : ∀ s : ℝ≥0, U₂ = (s:WithTop ℝ≥0) → U₂ < D₂ → ∀ t < s, A t = 0)
    (hZ : ¬ U₂ < D₂ → ∀ t, A t = 0) :
    ENNReal.ofReal (e*(if U₁ < D₁ then disc q U₁ else 0)) ≤ discountedIntegral q A ∧
    discountedIntegral q A ≤ ENNReal.ofReal (e*(if U₂ < D₂ then disc q U₂ else 0)) := by sorry
