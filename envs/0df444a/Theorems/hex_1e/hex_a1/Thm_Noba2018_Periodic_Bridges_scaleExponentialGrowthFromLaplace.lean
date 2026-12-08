-- Prove2me | Theorems.hex_1e.hex_a1.Thm_Noba2018_Periodic_Bridges_scaleExponentialGrowthFromLaplace
-- name    : Noba2018.Periodic.Bridges.scaleExponentialGrowthFromLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:37:33.093525+00:00
-- url     : https://prove2.me/theorems/1ea15050-074c-5c6d-ae05-a18200cd190b
-- title:
--   Scale Exponential Growth From Laplace
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scaleExponentialGrowthFromLaplace (W : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hN : ∀ z ≥ 0, 0 ≤ W z) (hMono : MonotoneOn W (Ici 0))
    (hInt : IntegrableOn (fun z : ℝ => Real.exp (-s*z)*W z) (Ioi 0)) :
    ∀ x ≥ 0, W x ≤
      ((∫ z in Ioi (0 : ℝ), Real.exp (-s*z)*W z)*Real.exp s)*Real.exp (s*x) := by sorry
