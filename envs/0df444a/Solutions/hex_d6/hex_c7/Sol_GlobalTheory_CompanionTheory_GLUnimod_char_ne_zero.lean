-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GLUnimod.char_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T19:26:06.015447+00:00
-- url     : https://prove2.me/submissions/f946411c-3c30-4356-a906-7f06033fe59b

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.ENNReal.Real

open scoped NNReal

set_option autoImplicit false

theorem solution {H : Type*} [Group H] (χ : H →* ℝ≥0) (g : H) : χ g ≠ 0 := by
  intro h
  simpa [h] using map_mul χ g g⁻¹
