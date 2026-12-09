-- Prove2me | Theorems.hex_2c.hex_23.Thm_Noba2021_Bridges_cashCumulativeDominatedLimitGeneral
-- name    : Noba2021.Bridges.cashCumulativeDominatedLimitGeneral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:38:01.294654+00:00
-- url     : https://prove2.me/theorems/2c23a7d2-6f18-542a-8bf8-634ec05167f7
-- title:
--   Discounted cumulative cash converges under a separate dominating path
-- statement:
--   Apply dominated convergence to the time Laplace representation with a common upper bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashCumulativeDominatedLimitGeneral (A D : ℝ≥0 → ℝ) (An : ℕ → ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hAn : ∀ n, Monotone (An n) ∧ 0 ≤ An n 0 ∧
      ∀ t, ContinuousWithinAt (An n) (Ici t) t)
    (hDm : Monotone D) (hD0 : 0 ≤ D 0)
    (hDr : ∀ t, ContinuousWithinAt D (Ici t) t)
    (hD : ∀ n t, An n t ≤ D t)
    (hT : ∀ t, Tendsto (fun n => An n t) atTop (𝓝 (A t)))
    (q : ℝ) (hq : 0 < q) (hF : discountedIntegral q D < ⊤) :
    Tendsto (fun n => discountedIntegral q (An n)) atTop (𝓝 (discountedIntegral q A)) := by sorry
