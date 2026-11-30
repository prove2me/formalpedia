-- Prove2me | Theorems.hex_46.hex_24.Thm_Kyprianou_Ch05_nonnegativeLawCharacteristicFromRealAnchorV1
-- name    : Kyprianou.Ch05.nonnegativeLawCharacteristicFromRealAnchorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:25:00.942174+00:00
-- url     : https://prove2.me/theorems/4624d500-3732-4c69-9693-38fa158808b2
-- title:
--   Characteristic function from nonnegative Laplace anchor
-- statement:
--   The characteristic function of a nonnegative law is determined by its real Laplace anchor and a positive jump exponent.
-- source:
--   Kyprianou (2006), Ch. 5, bivariate marginal-law identification.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.nonnegativeLawCharacteristicFromRealAnchorV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : M (Iio (0 : ℝ)) = 0)
    (Pi : Measure ℝ) (hi : Integrable (fun x : ℝ => min (1 : ℝ) |x|) (Pi.restrict (Ioi 0)))
    (d : ℝ) (hd : 0 ≤ d) (t : NNReal)
    (ha : ∀ x : ℝ, 0 < x → (∫ y, Complex.exp (-(x : ℂ) * (y : ℂ)) ∂M) =
      Complex.exp (-((t : ℝ) : ℂ) * ((d : ℂ) * (x : ℂ) +
        ∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(x : ℂ) * (y : ℂ))) ∂Pi)))
    (u : ℝ) : charFun M u =
      Complex.exp (((t : ℝ) : ℂ) *
        (∫ y in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((u*y : ℝ) : ℂ)) - 1) ∂Pi)
        + ((d*(t : ℝ)*u : ℝ) : ℂ)*Complex.I) := by sorry
