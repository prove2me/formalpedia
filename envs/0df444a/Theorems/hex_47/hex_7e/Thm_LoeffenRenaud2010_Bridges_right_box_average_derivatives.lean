-- Prove2me | Theorems.hex_47.hex_7e.Thm_LoeffenRenaud2010_Bridges_right_box_average_derivatives
-- name    : LoeffenRenaud2010.Bridges.right_box_average_derivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:56:24.905202+00:00
-- url     : https://prove2.me/theorems/477e9b02-e03e-5920-a214-472211c65155
-- title:
--   Right box averaging has the averaged first and second derivatives
-- statement:
--   Differentiate the endpoint primitives on the positive band. The derivative of the original candidate is locally Lipschitz, so absolute continuity supplies the identity for the averaged second derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal Topology Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_box_average_derivatives (v : ℝ → ℝ) (hvM : Measurable v)
    (hvI : ∀ a b, IntervalIntegrable v volume a b)
    (hvD : ∀ x > 0, DifferentiableAt ℝ v x)
    (hvL : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ L : ℝ≥0, LipschitzOnWith L (deriv v) (Icc a b))
    (e : ℝ) (he : 0 < e) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    ∀ x > -e,
      HasDerivAt B ((∫ t in (x+e)..(x+2*e), deriv v t)/e) x ∧
      iteratedDeriv 2 B x = (∫ t in (x+e)..(x+2*e), iteratedDeriv 2 v t)/e := by
  sorry
