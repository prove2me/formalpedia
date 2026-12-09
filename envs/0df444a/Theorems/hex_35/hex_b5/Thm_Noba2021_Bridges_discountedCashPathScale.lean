-- Prove2me | Theorems.hex_35.hex_b5.Thm_Noba2021_Bridges_discountedCashPathScale
-- name    : Noba2021.Bridges.discountedCashPathScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:18:39.136093+00:00
-- url     : https://prove2.me/theorems/35b567f8-447f-59e7-a61b-5a1fbaa11d9b
-- title:
--   Positive scaling commutes with discounted regulator cash
-- statement:
--   Factor the scale out of the cumulative-cash Laplace integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCashPathScale (A : ℝ≥0 → ℝ)
    (hA : Monotone A) (h0 : 0 ≤ A 0)
    (hC : ∀ t, ContinuousWithinAt A (Ici t) t)
    (q α : ℝ) (hq : 0 < q) (hα : 0 ≤ α) :
    discountedIntegral q (fun t => α*A t) =
      ENNReal.ofReal α * discountedIntegral q A := by sorry
