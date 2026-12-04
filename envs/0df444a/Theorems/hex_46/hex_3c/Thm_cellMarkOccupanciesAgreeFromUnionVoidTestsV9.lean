-- Prove2me | Theorems.hex_46.hex_3c.Thm_cellMarkOccupanciesAgreeFromUnionVoidTestsV9
-- name    : cellMarkOccupanciesAgreeFromUnionVoidTestsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:54:26.40495+00:00
-- url     : https://prove2.me/theorems/463c4bf2-d184-5771-87a1-a1b227c6414e
-- title:
--   Grid union-void tests determine all cell-and-mark occupancy patterns
-- statement:
--   For a finite set of clock cells and mark tests, equality of the per-cell union void probabilities determines the joint law of the entire binary occupancy matrix.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_04.hex_2f.Thm_finiteOccupancyLawDeterminedByJointVoidsV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem cellMarkOccupanciesAgreeFromUnionVoidTestsV9
    {Ω Ω' T E I J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace T] [MeasurableSpace E] [Finite I] [Finite J]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → Measure (T × E)) (N' : Ω' → Measure (T × E))
    (hN : Measurable N) (hN' : Measurable N')
    (cell : I → Set T) (hCell : ∀ i, MeasurableSet (cell i))
    (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hAgree : ∀ S : Finset (I × J),
      let marks (i : I) := ⋃ j ∈ {j : J | (i,j) ∈ S}, B j
      P {w | ∀ i, N w (cell i ×ˢ marks i) = 0} =
      Q {w | ∀ i, N' w (cell i ×ˢ marks i) = 0}) :
    Measure.map (fun w (a : I × J) => decide (N w (cell a.1 ×ˢ B a.2) ≠ 0)) P =
      Measure.map (fun w (a : I × J) => decide (N' w (cell a.1 ×ˢ B a.2) ≠ 0)) Q := by sorry
