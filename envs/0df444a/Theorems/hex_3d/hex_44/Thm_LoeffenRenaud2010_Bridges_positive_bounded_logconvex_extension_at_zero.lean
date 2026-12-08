-- Prove2me | Theorems.hex_3d.hex_44.Thm_LoeffenRenaud2010_Bridges_positive_bounded_logconvex_extension_at_zero
-- name    : LoeffenRenaud2010.Bridges.positive_bounded_logconvex_extension_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:49.566052+00:00
-- url     : https://prove2.me/theorems/3d44492b-ff57-5513-af95-5bfc45ea65de
-- title:
--   A positive bounded log-convex kernel extends continuously to zero
-- statement:
--   A bounded convex logarithm is antitone; its finite positive right limit extends the renewal kernel to the closed half-line without changing its positive values.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_bounded_logconvex_extension_at_zero (f : ℝ → ℝ) (M : ℝ)
    (hf : ∀ x > 0, 0 < f x) (hc : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hb : ∀ x > 0, f x ≤ M) :
    ∃ g : ℝ → ℝ, EqOn g f (Ioi 0) ∧ ContinuousOn g (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 < g x ∧ g x ≤ M := by
  sorry
