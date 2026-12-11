-- Prove2me | Theorems.hex_3a.hex_df.Thm_Mata2024_Bridges_discountStieltjesCashUpper
-- name    : Mata2024.Bridges.discountStieltjesCashUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:10:45.79581+00:00
-- url     : https://prove2.me/theorems/3adfe3b0-fccc-5321-bc88-b9a6bc12c666
-- title:
--   Variable-discount cash comparison from cumulative inequalities
-- statement:
--   A pathwise inequality between cumulative nonnegative cash flows passes through the discount, with the initial constant counted at time zero.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.discountStieltjesCashUpper (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a b x : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ b) (hx : 0 ≤ x)
    (L B R : ℝ≥0 → ℝ)
    (hLm : Monotone L) (hL0 : 0 ≤ L 0) (hLr : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hBm : Monotone B) (hB0 : 0 ≤ B 0) (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hRm : Monotone R) (hR0 : 0 ≤ R 0) (hRr : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hPath : ∀ t, L t ≤ x+B t+R t) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    let cash (A : ℝ≥0 → ℝ) := ∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A
    cash L ≤ ENNReal.ofReal x + cash B + cash R := by sorry
