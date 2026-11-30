-- Prove2me | Theorems.hex_40.hex_ee.Thm_Kyprianou_Ch05_driftIncrementBoundFromMonotoneV1
-- name    : Kyprianou.Ch05.driftIncrementBoundFromMonotoneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:32:05.656139+00:00
-- url     : https://prove2.me/theorems/40eea9ae-9b6a-4be2-ad56-5fe91934edc8
-- title:
--   Monotone remainder gives drift increment bound
-- statement:
--   Monotone remainder gives drift increment bound
-- source:
--   Kyprianou (2006), Theorem 5.7, supporting lemma

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.driftIncrementBoundFromMonotoneV1
    (f : Real → Real) (d : Real) (h : Monotone (fun t => f t-d*t)) :
    ∀ s t : Real, s ≤ t → d*(t-s) ≤ f t-f s := by sorry
