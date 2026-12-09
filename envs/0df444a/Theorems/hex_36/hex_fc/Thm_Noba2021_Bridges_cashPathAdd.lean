-- Prove2me | Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
-- name    : Noba2021.Bridges.cashPathAdd
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:31:08.20835+00:00
-- url     : https://prove2.me/theorems/36fc5f52-3bf6-513b-9431-11164b212fd7
-- title:
--   Stieltjes cash is additive for monotone regulators
-- statement:
--   Adding two nonnegative cumulative paths adds their measures and discounted cash.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cashPathAdd (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    (q : ℝ) :
    discountedIntegral q (fun t => A t+C t) =
      discountedIntegral q A + discountedIntegral q C := by sorry
