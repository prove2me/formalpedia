-- Prove2me | Theorems.hex_09.hex_a5.Thm_Noba2018_Periodic_strictPositiveTiltedScore
-- name    : Noba2018.Periodic.strictPositiveTiltedScore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:03:44.058178+00:00
-- url     : https://prove2.me/theorems/09a5c448-2aab-5a19-95bf-743c01f72b7e
-- title:
--   Strict positivity of the tilted barrier score
-- statement:
--   Use the strictly increasing actual scale under its Laplace tail representation to prove the score stays positive.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

/-- The exponentially tilted positive tail strictly exceeds the endpoint
value when the scale is strictly increasing on nonnegative reserves. -/

theorem Noba2018.Periodic.strictPositiveTiltedScore (W : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hW : StrictMonoOn W (Ici 0))
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    ∀ b ≥ 0, W b < θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (b+y)) := by sorry
