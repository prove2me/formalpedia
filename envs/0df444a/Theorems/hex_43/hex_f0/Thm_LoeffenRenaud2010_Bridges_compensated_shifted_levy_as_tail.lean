-- Prove2me | Theorems.hex_43.hex_f0.Thm_LoeffenRenaud2010_Bridges_compensated_shifted_levy_as_tail
-- name    : LoeffenRenaud2010.Bridges.compensated_shifted_levy_as_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:01:34.833841+00:00
-- url     : https://prove2.me/theorems/43f00d0b-a835-5e4c-92a0-3c9a282bfcd2
-- title:
--   The shifted jump exponent equals a strict-tail transform and drift correction
-- statement:
--   The negative jumps truncated toward zero are finite, so their uncorrected exponent is minus the parameter times the strict-tail transform. Keep the original compensation as an explicit drift term.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.compensated_shifted_levy_as_tail (ν : Measure ℝ) (δ θ : ℝ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    let z := fun y : ℝ => min (y+δ) 0
    let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
    (∫ y in Iio (0 : ℝ), Real.exp (θ*z y)-1-θ*z y*c y ∂ν) =
      -θ*(∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*LoeffenRenaud2010.jumpTail η x) -
        θ*(∫ y in Iio (0 : ℝ), z y*c y ∂ν) := by
  sorry
