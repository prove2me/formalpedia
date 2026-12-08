-- Prove2me | Theorems.hex_0c.hex_e2.Thm_Noba2018_Periodic_bernsteinDensityIntegrable
-- name    : Noba2018.Periodic.bernsteinDensityIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:55.895769+00:00
-- url     : https://prove2.me/theorems/0ce2e1d2-d275-502d-886b-0766a7101a22
-- title:
--   Bernstein density integrable
-- statement:
--   The positive-jump-size Bernstein mixture has the weighted integrability of the original Lévy density.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.bernsteinDensityIntegrable (π : ℝ → ℝ) (η : Measure ℝ)
    (hanti : AntitoneOn π (Ioi 0))
    (hpos : ∃ x > 0, 0 < π x)
    (hrep : ∀ x > 0, π x = ∫ t in Ici (0:ℝ), Real.exp (-x*t) ∂η) :
    ∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ici 0) η := by sorry
