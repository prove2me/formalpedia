-- Prove2me | Theorems.hex_17.hex_45.Thm_Kyprianou_Ch04_exercise45SimpleAtomTimeInjectiveV1
-- name    : Kyprianou.Ch04.exercise45SimpleAtomTimeInjectiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:30:55.00708+00:00
-- url     : https://prove2.me/theorems/1745e7fd-ce78-5129-a193-7cb1bff7be40
-- title:
--   Unit atoms in simple time fibres have distinct times
-- statement:
--   Unit atoms in simple time fibres have distinct times
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Unit atoms of simple time fibres have distinct time coordinates. -/
theorem Kyprianou.Ch04.exercise45SimpleAtomTimeInjectiveV1 (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hMem : ∀ p, p ∈ F ↔ μ {p} = 1)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q := by
  sorry
