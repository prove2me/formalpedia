-- Prove2me | Theorems.hex_07.hex_9e.Thm_Kyprianou_Ch05_creepingAddGraphNullV1
-- name    : Kyprianou.Ch05.creepingAddGraphNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:19.209604+00:00
-- url     : https://prove2.me/theorems/079ef37f-2fd2-4b15-a4d1-97c68404b94e
-- title:
--   creepingAddGraphNullV1
-- statement:
--   Tonelli interchanges the two integrals, and each first-variable section is an atomless singleton.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingAddGraphNullV1 (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ v : ℝ, U {v} = 0) (x : ℝ) :
    (∫⁻ v, ∫⁻ j, (if v + j = x then (1 : ℝ≥0∞) else 0) ∂Pi ∂U) = 0 := by sorry
