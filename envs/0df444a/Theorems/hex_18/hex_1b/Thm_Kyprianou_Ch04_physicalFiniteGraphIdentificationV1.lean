-- Prove2me | Theorems.hex_18.hex_1b.Thm_Kyprianou_Ch04_physicalFiniteGraphIdentificationV1
-- name    : Kyprianou.Ch04.physicalFiniteGraphIdentificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:05:04.841226+00:00
-- url     : https://prove2.me/theorems/181b5e14-8cb4-4a5d-a6ae-7ce89bf52b35
-- title:
--   physicalFiniteGraphIdentificationV1
-- statement:
--   A finite set of marked points matching exactly the physical jump graph determines the restricted path jump measure.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch04.physicalFiniteGraphIdentificationV1 {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hX : Measurable (fun t => X t w)) (hL : Measurable (fun t => L t w))
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R)
    (F : Finset (ℝ × ℝ))
    (hF : ∀ p, p ∈ F ↔ ∃ t : NNReal, 0 < t ∧ X t w ≠ L t w ∧
      ((t : ℝ), X t w - L t w) ∈ R ∧ p = ((t : ℝ), X t w - L t w)) :
    (Kyprianou.Ch04.pathJumpMeasure X L w).restrict R = ∑ p ∈ F, Measure.dirac p := by
  sorry
