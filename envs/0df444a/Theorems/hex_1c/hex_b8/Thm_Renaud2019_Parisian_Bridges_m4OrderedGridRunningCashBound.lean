-- Prove2me | Theorems.hex_1c.hex_b8.Thm_Renaud2019_Parisian_Bridges_m4OrderedGridRunningCashBound
-- name    : Renaud2019.Parisian.Bridges.m4OrderedGridRunningCashBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:01:56.793579+00:00
-- url     : https://prove2.me/theorems/1cb8f958-dee3-5d8e-b6fa-6e38d521f093
-- title:
--   Running grid cash is bounded by the original requests
-- statement:
--   Find the last completed grid node; its prefix bound applies to all cash before the current time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic

open scoped NNReal BigOperators
set_option autoImplicit false

/-- Cash accumulated strictly before a calendar time is bounded by the
original request whenever each completed grid prefix is bounded by the
request after every one of its last nodes. -/

theorem Renaud2019.Parisian.Bridges.m4OrderedGridRunningCashBound (g : ℕ → ℝ≥0) (hg : StrictMono g) (d : ℕ → ℝ) (N : ℕ)
    (t : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hBound : ∀ j < N, g j < t → (∑ i ∈ Finset.range (j+1), d i) ≤ a) :
    (∑ j : Fin N, if g j < t then d j else 0) ≤ a := by sorry
