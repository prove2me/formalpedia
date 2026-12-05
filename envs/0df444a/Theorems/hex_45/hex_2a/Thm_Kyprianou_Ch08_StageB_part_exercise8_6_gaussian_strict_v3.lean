-- Prove2me | Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch08_StageB_part_exercise8_6_gaussian_strict_v3
-- name    : Kyprianou.Ch08.StageB.part_exercise8_6_gaussian_strict_v3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:33:26.391089+00:00
-- url     : https://prove2.me/theorems/452a97b6-97d5-518a-8e22-51abdb5d638a
-- title:
--   Exercise 8.6: Gaussian downward creeping at strictly negative levels
-- statement:
--   Let a spectrally negative Lévy process start at zero, with positive Gaussian variance and its zero-scale function W. At every strictly negative level x, the first strict lower-passage contact probability equals half the Gaussian variance times the right derivative of W at −x, minus the product of that same factor with Φ(0)W(−x). This is the interior Gaussian creeping formula; the starting-level endpoint is handled separately.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.6.

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.part_exercise8_6_gaussian_strict_v3
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (x : ℝ) (hx : x < 0) (hσ : 0 < D.gaussianCoefficient ^ 2) :
    HasDerivWithinAt (W 0)
      (derivWithin (W 0) (Ici (-x)) (-x))
      (Ici (-x)) (-x) ∧
    (P {ω | postPassageValue D.X (tauMinus D.X x ω) ω = some x}).toReal =
      D.gaussianCoefficient ^ 2 / 2 *
       (derivWithin (W 0) (Ici (-x)) (-x) - Phi ψ 0 * W 0 (-x)) := by
  sorry
