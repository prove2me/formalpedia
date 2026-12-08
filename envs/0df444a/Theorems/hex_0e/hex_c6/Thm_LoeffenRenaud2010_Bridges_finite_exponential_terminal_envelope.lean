-- Prove2me | Theorems.hex_0e.hex_c6.Thm_LoeffenRenaud2010_Bridges_finite_exponential_terminal_envelope
-- name    : LoeffenRenaud2010.Bridges.finite_exponential_terminal_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:23.117288+00:00
-- url     : https://prove2.me/theorems/0ec6842f-750a-565c-bd2a-b66707deee82
-- title:
--   A finite signed exponential payoff has a simple upper-reserve absolute envelope
-- statement:
--   Bound absolute coefficients separately using an upper reserve bound and nonnegative rates.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_exponential_terminal_envelope (N : ℕ) (c : ℕ → ℝ) (q t r B : ℝ)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hr : r ≤ B) :
    ‖Real.exp (-q*t) * (∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*r))‖ ≤
      ∑ i ∈ Finset.range N, |c i| * Real.exp ((i:ℝ)*B) := by
  sorry
