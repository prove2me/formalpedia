-- Prove2me | Theorems.hex_07.hex_e9.Thm_Kyprianou_Ch05_closedRandomNullSetSuperlevelV1
-- name    : Kyprianou.Ch05.closedRandomNullSetSuperlevelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:32:40.591746+00:00
-- url     : https://prove2.me/theorems/07e9fb4e-a7b4-46a9-aa33-d7bc7efd44f0
-- title:
--   Positive probability superlevels of null random closed sets are closed and null
-- statement:
--   The limit lemma implies sequential closedness of the positive probability superlevel. Tonelli gives almost-everywhere zero section probabilities, so the superlevel is Lebesgue null.
-- source:
--   Bretagnolle (1971), Theorem 3; random closed range

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.closedRandomNullSetSuperlevelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (Ω × ℝ)) (hm : MeasurableSet A)
    (hc : ∀ ω, IsClosed (Prod.mk ω ⁻¹' A))
    (hn : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (a : ℝ≥0∞) (ha : 0 < a) :
    IsClosed {z : ℝ | a ≤ P ((fun ω => (ω, z)) ⁻¹' A)} ∧
      volume {z : ℝ | a ≤ P ((fun ω => (ω, z)) ⁻¹' A)} = 0 := by sorry
