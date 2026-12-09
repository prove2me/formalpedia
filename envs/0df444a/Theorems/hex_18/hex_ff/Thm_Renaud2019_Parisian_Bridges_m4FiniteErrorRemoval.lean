-- Prove2me | Theorems.hex_18.hex_ff.Thm_Renaud2019_Parisian_Bridges_m4FiniteErrorRemoval
-- name    : Renaud2019.Parisian.Bridges.m4FiniteErrorRemoval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:29.302469+00:00
-- url     : https://prove2.me/theorems/18ff704a-08af-5841-a19f-6c7d9a94c18a
-- title:
--   Finite error removal
-- statement:
--   Uniform finite-horizon ε-errors vanish at every nonnegative extended target, including infinite values.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic

open scoped NNReal ENNReal
set_option autoImplicit false

/-- Uniform finite-horizon ε-errors vanish at every nonnegative extended
target, including infinite values. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteErrorRemoval (n : ℕ) (u v : ℝ≥0∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → u ≤ v+(n:ℝ≥0∞)*ε) :
    u ≤ v := by sorry
