-- Prove2me | Theorems.hex_26.hex_61.Thm_Noba2018_Periodic_Bridges_killedSquareControl
-- name    : Noba2018.Periodic.Bridges.killedSquareControl
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:33:31.020921+00:00
-- url     : https://prove2.me/theorems/2661fa7a-91ff-58a8-bf54-9ede38e2a277
-- title:
--   Killed Square Control
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedSquareControl {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (hμ : μ ≤ ν) (X : Ω → ℝ) (s m₀ m₁ m₂ : ℝ)
    (h₀ : Integrable (fun _ : Ω => (1:ℝ)) ν)
    (h₁ : Integrable (fun w => Real.exp (s*X w)) ν)
    (h₂ : Integrable (fun w => Real.exp (2*s*X w)) ν)
    (hM₀ : (∫ _ : Ω, (1:ℝ) ∂ν) = m₀)
    (hM₁ : (∫ w, Real.exp (s*X w) ∂ν) = m₁)
    (hM₂ : (∫ w, Real.exp (2*s*X w) ∂ν) = m₂) :
    Integrable (fun w => (Real.exp (s*X w)-1)^2) μ ∧
      (∫ w, (Real.exp (s*X w)-1)^2 ∂μ) ≤ m₂-2*m₁+m₀ := by sorry
