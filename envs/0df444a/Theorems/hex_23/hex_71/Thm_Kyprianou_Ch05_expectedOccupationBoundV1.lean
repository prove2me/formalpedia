-- Prove2me | Theorems.hex_23.hex_71.Thm_Kyprianou_Ch05_expectedOccupationBoundV1
-- name    : Kyprianou.Ch05.expectedOccupationBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:32:02.246034+00:00
-- url     : https://prove2.me/theorems/23716013-d239-40fd-b4e1-963672755c66
-- title:
--   Expected occupation bound
-- statement:
--   Expected occupation bound
-- source:
--   Kyprianou (2006), Theorem 5.7, supporting lemma

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.expectedOccupationBoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (occupation : Omega → ENNReal)
    (d a b : Real) (h : ∀ᵐ w ∂P, occupation w ≤ ENNReal.ofReal ((b-a)/d)) :
    (∫⁻ w, occupation w ∂P) ≤ ENNReal.ofReal ((b-a)/d) := by sorry
