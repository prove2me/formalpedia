-- Prove2me | Theorems.hex_44.hex_59.Thm_Kyprianou_Ch04_exercise45CanonicalAtomicWindowIntegrableV1
-- name    : Kyprianou.Ch04.exercise45CanonicalAtomicWindowIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:21:10.491204+00:00
-- url     : https://prove2.me/theorems/4459188f-3af9-419d-a2bd-7f1807bbd75d
-- title:
--   A finite sum of marked Dirac masses integrates the mark
-- statement:
--   A finite sum of marked Dirac masses integrates the mark
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- A finite sum of unit marked Dirac masses integrates the mark coordinate. -/
theorem Kyprianou.Ch04.exercise45CanonicalAtomicWindowIntegrableV1 (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ = ∑ p ∈ F, Measure.dirac p) :
    Integrable Prod.snd μ := by
  sorry
