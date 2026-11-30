-- Prove2me | Theorems.hex_48.hex_65.Thm_Kyprianou_Ch04_finiteDiracMarkIntegrableV1
-- name    : Kyprianou.Ch04.finiteDiracMarkIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:05:07.841956+00:00
-- url     : https://prove2.me/theorems/4865e050-f903-487e-a459-07e275dce868
-- title:
--   finiteDiracMarkIntegrableV1
-- statement:
--   Every real-valued function is integrable against a finite sum of point masses.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteDiracMarkIntegrableV1 (F : Finset (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    Integrable g (∑ p ∈ F, Measure.dirac p) := by
  sorry
