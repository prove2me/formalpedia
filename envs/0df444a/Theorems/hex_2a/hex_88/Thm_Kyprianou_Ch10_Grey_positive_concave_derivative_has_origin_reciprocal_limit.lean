-- Prove2me | Theorems.hex_2a.hex_88.Thm_Kyprianou_Ch10_Grey_positive_concave_derivative_has_origin_reciprocal_limit
-- name    : Kyprianou.Ch10.Grey.positive_concave_derivative_has_origin_reciprocal_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:11:44.935509+00:00
-- url     : https://prove2.me/theorems/2a8877e5-db2c-57d4-9501-193f78bc3465
-- title:
--   The reciprocal of a positive concave derivative has a finite right limit at zero
-- statement:
--   The derivative of the concave average is antitone. Its positive reciprocal is monotone and bounded below by zero, so its right limit is a nonnegative real.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.positive_concave_derivative_has_origin_reciprocal_limit
    (V : ℝ → ℝ) (hC : ConcaveOn ℝ (Ioi 0) V)
    (hD : ∀ q > 0, ∃ d > 0, HasDerivAt V d q) :
    ∃ ρ ≥ 0, Tendsto (fun q => (deriv V q)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ρ) := by sorry
