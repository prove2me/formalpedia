-- Prove2me | Theorems.hex_3d.hex_86.Thm_LoeffenRenaud2010_Bridges_discrete_volterra_error_bound
-- name    : LoeffenRenaud2010.Bridges.discrete_volterra_error_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:47.500102+00:00
-- url     : https://prove2.me/theorems/3d8677c7-cec1-5313-ac2e-a3f4feb72b06
-- title:
--   A discrete Volterra error recursion has an exponential bound
-- statement:
--   Bound the prefix sum recursively, then use induction to bound each error. This gives uniform stability of the discretized continuous renewal equation in Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discrete_volterra_error_bound (e : ℕ → ℝ) (δ c : ℝ) (hc : 0 ≤ c)
    (he : ∀ n : ℕ, e n ≤ δ + c * ∑ i ∈ Finset.range n, e i) :
    ∀ n : ℕ, e n ≤ δ * (1 + c) ^ n := by
  sorry
