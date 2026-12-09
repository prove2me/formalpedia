-- Prove2me | Theorems.hex_2f.hex_ca.Thm_Noba2021_Bridges_discountedCashCutoff
-- name    : Noba2021.Bridges.discountedCashCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:49:34.085575+00:00
-- url     : https://prove2.me/theorems/2fcaed5b-fcff-55cc-acfb-f6b03afe6d04
-- title:
--   Discounted cash bounds at a cutoff
-- statement:
--   Bound the discount before and after the cutoff with the cumulative Stieltjes mass.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCashCutoff (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q)
    (s : ℝ≥0) (e : ℝ) (hb : ∀ t, A t ≤ e) :
    ENNReal.ofReal (Real.exp (-q*(s:ℝ))) * ENNReal.ofReal (A s) ≤ discountedIntegral q A ∧
    ((∀ t < s, A t = 0) →
      discountedIntegral q A ≤ ENNReal.ofReal (Real.exp (-q*(s:ℝ))) * ENNReal.ofReal e) := by sorry
