-- Prove2me | Theorems.hex_32.hex_41.Thm_Kyprianou_Ch04_exercise45SimpleAtomUnitV1
-- name    : Kyprianou.Ch04.exercise45SimpleAtomUnitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:30:55.152189+00:00
-- url     : https://prove2.me/theorems/324151e0-a394-40de-90f8-534bdf3e4b68
-- title:
--   Integer-valued masses in simple time fibres are zero or one
-- statement:
--   Integer-valued masses in simple time fibres are zero or one
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Integer-valued singleton masses in simple time fibres are zero or one. -/
theorem Kyprianou.Ch04.exercise45SimpleAtomUnitV1 (μ : Measure (ℝ × ℝ))
    (hNat : ∀ p : ℝ × ℝ, ∃ n : ℕ, μ {p} = n)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∀ p : ℝ × ℝ, μ {p} = 0 ∨ μ {p} = 1 := by
  sorry
