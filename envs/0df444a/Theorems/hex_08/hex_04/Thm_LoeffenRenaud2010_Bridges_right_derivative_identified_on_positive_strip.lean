-- Prove2me | Theorems.hex_08.hex_04.Thm_LoeffenRenaud2010_Bridges_right_derivative_identified_on_positive_strip
-- name    : LoeffenRenaud2010.Bridges.right_derivative_identified_on_positive_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:20:36.348302+00:00
-- url     : https://prove2.me/theorems/08042f23-3c93-5fc1-bb44-2b909e0cafac
-- title:
--   Agreement on a positive strip identifies right derivatives at zero
-- statement:
--   Restrict to a neighborhood inside the strip and use uniqueness of the derivative within the nonnegative half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_derivative_identified_on_positive_strip (A B : ℝ → ℝ) (a b φ : ℝ) (hφ : 0 < φ)
    (hEq : ∀ t : ℝ, 0 ≤ t → t < φ → A t = B t)
    (hA : HasDerivWithinAt A a (Ici 0) 0)
    (hB : HasDerivWithinAt B b (Ici 0) 0) : a = b := by
  sorry
