-- Prove2me | Theorems.hex_38.hex_00.Thm_Noba2021_Bridges_rightPrimitiveSlopeAtZero
-- name    : Noba2021.Bridges.rightPrimitiveSlopeAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:22.281639+00:00
-- url     : https://prove2.me/theorems/3800e72f-45ab-530d-8eaa-240385cdd1de
-- title:
--   A primitive has the right limiting slope of its integrand
-- statement:
--   Bound the average deviation over the shrinking positive interval by the right-limit deviation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rightPrimitiveSlopeAtZero (w d : ℝ → ℝ) (a β : ℝ) (ha : 0<a)
    (hI : ∀ x∈Ioo 0 a, IntervalIntegrable d volume 0 x)
    (hP : ∀ x∈Ioo 0 a, w x-w 0=∫ z in (0:ℝ)..x,d z)
    (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 β)) :
    Tendsto (fun x : ℝ => (w x-w 0)/x) (𝓝[>] (0:ℝ)) (𝓝 β) := by sorry
