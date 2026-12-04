-- Prove2me | Theorems.hex_45.hex_a4.Thm_signedBoundedVariationCanonicalDriftGivesAllSameSignHitsV1
-- name    : signedBoundedVariationCanonicalDriftGivesAllSameSignHitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:37:44.141816+00:00
-- url     : https://prove2.me/theorems/45a44ce7-d40b-5980-815a-722f9bf3860e
-- title:
--   A nonzero canonical bounded-variation drift gives all same-sign point hits
-- statement:
--   For a real bounded-variation Lévy process, every level with the same nonzero sign as its canonical drift is hit with positive probability at a strictly positive time.
-- source:
--   Kyprianou (2006), Theorem 7.12 and Exercise 7.6(ii).

import Mathlib
import Theorems.hex_de.hex_83.Thm_positiveCanonicalDriftImpliesCreepingAtEveryPositiveLevelV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open Set Filter MeasureTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem signedBoundedVariationCanonicalDriftGivesAllSameSignHitsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
    (hT : IsLevyKhintchineTriplet P X b σ Pi)
    (hBV : σ = 0 ∧ (∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂Pi) < ⊤) :
    let d := b - ∫ y in {y : ℝ | |y| < 1}, y ∂Pi
    (0 < d → ∀ x : ℝ, 0 < x → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}) ∧
    (d < 0 → ∀ x : ℝ, x < 0 → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}) := by sorry
