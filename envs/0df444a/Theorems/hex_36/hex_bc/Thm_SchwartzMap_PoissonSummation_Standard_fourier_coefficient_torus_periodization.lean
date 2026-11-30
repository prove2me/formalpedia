-- Prove2me | Theorems.hex_36.hex_bc.Thm_SchwartzMap_PoissonSummation_Standard_fourier_coefficient_torus_periodization
-- name    : SchwartzMap.PoissonSummation.Standard.fourier_coefficient_torus_periodization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:04.614989+00:00
-- url     : https://prove2.me/theorems/36bcebb6-635b-43d2-8d50-a20e48eaa5b3
-- title:
--   SchwartzMap.PoissonSummation.Standard.fourier_coefficient_torus_periodization
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators FourierTransform
open MeasureTheory
open SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
variable {d : ℕ}
open UnitAddTorus
variable (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))

theorem SchwartzMap.PoissonSummation.Standard.fourier_coefficient_torus_periodization (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusDescendedPeriodization (d := d) f) n =
      𝓕 (fun x : (EuclideanSpace ℝ (Fin d)) => f x) (SchwartzMap.PoissonSummation.Standard.embeddedIntegerVector (d := d) n) := by sorry
