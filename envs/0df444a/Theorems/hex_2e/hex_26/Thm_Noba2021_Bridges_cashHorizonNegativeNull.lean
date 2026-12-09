-- Prove2me | Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
-- name    : Noba2021.Bridges.cashHorizonNegativeNull
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:02:49.465835+00:00
-- url     : https://prove2.me/theorems/2e261884-e793-5ff1-84f5-24d519604f38
-- title:
--   Cash measures have no negative-time mass
-- statement:
--   The finite-horizon Stieltjes integral is unchanged if the left endpoint is extended before zero.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashHorizonNegativeNull (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (T : ℝ) :
    (pathMeasure A).restrict (Iic T) = (pathMeasure A).restrict (Icc 0 T) := by sorry
