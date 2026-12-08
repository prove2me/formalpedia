-- Prove2me | Theorems.hex_3c.hex_3e.Thm_LoeffenRenaud2010_Bridges_antitone_derivative_limit_from_unit_increments
-- name    : LoeffenRenaud2010.Bridges.antitone_derivative_limit_from_unit_increments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:52:29.164857+00:00
-- url     : https://prove2.me/theorems/3c3e191a-d9e9-5dd5-a8aa-a27263fc40ed
-- title:
--   An antitone derivative shares the limit of unit increments
-- statement:
--   Use the mean value theorem on the two neighboring unit intervals to squeeze the derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.antitone_derivative_limit_from_unit_increments (f : ℝ → ℝ) (L : ℝ)
    (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hm : AntitoneOn (deriv f) (Ioi 0))
    (hf : Tendsto (fun x : ℝ => f (x + 1) - f x) atTop (𝓝 L)) :
    Tendsto (deriv f) atTop (𝓝 L) := by
  sorry
