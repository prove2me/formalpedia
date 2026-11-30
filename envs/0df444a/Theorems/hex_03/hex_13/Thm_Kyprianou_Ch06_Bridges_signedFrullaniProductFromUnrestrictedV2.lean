-- Prove2me | Theorems.hex_03.hex_13.Thm_Kyprianou_Ch06_Bridges_signedFrullaniProductFromUnrestrictedV2
-- name    : Kyprianou.Ch06.Bridges.signedFrullaniProductFromUnrestrictedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:55:24.834712+00:00
-- url     : https://prove2.me/theorems/03137614-eeb8-581c-a37b-56eaea639b43
-- title:
--   Signed Frullani factors multiply to the unrestricted rational transform
-- statement:
--   Add the integrable signed kernels, use the proved complex Frullani identity and exponentiate the sum. The nonpositive real part ensures the log argument is nonzero.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set
open scoped Real
set_option autoImplicit false

/-- The unrestricted Frullani factor splits into the product of the strict
positive and negative transforms once the zero-height contribution vanishes. -/
theorem Kyprianou.Ch06.Bridges.signedFrullaniProductFromUnrestrictedV2 (p : Real) (hp : 0 < p) (z : Complex) (hz : z.re ≤ 0)
    (f g : Real → Complex)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (he : ∀ᵐ t ∂(volume.restrict (Ioi (0 : Real))),
      f t + g t = ((1 : Complex) - Complex.exp (z * (t : Complex))) *
        (Complex.exp (-(p : Complex) * (t : Complex)) / (t : Complex))) :
    Complex.exp (-(∫ t in Ioi (0 : Real), f t)) *
      Complex.exp (-(∫ t in Ioi (0 : Real), g t)) =
      (p : Complex) / ((p : Complex)-z) := by
  sorry
