-- Prove2me | Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
-- name    : Renaud2019.Parisian.Bridges.m4OrderedFiniteGridSums
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:01:56.763789+00:00
-- url     : https://prove2.me/theorems/2e2b778e-66fe-577d-aea5-edf7e0f66cf1
-- title:
--   Strictly ordered grid sums split into earlier and current payments
-- statement:
--   Earlier nodes give the preceding finite prefix, and only the identical node can give the current atom.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic

open scoped NNReal BigOperators
set_option autoImplicit false

/-- At each strictly ordered finite grid node the earlier cash sum is the
corresponding prefix, while only its own dividend occurs at that node. -/

theorem Renaud2019.Parisian.Bridges.m4OrderedFiniteGridSums (g : ℕ → ℝ≥0) (hg : StrictMono g) (d : ℕ → ℝ) (N : ℕ) :
    ∀ k < N,
    ((∑ j : Fin N, if g j < g k then d j else 0) = ∑ j ∈ Finset.range k, d j) ∧
    ((∑ j : Fin N, if g j = g k then d j else 0) = d k) := by sorry
