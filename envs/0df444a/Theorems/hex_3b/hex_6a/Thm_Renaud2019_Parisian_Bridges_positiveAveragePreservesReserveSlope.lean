-- Prove2me | Theorems.hex_3b.hex_6a.Thm_Renaud2019_Parisian_Bridges_positiveAveragePreservesReserveSlope
-- name    : Renaud2019.Parisian.Bridges.positiveAveragePreservesReserveSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:39.021043+00:00
-- url     : https://prove2.me/theorems/3b6a949e-1870-5a81-97c5-c684b67d5f97
-- title:
--   Positive average preserves reserve slope
-- statement:
--   The positive average preserves reserve slope step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveAveragePreservesReserveSlope (g ρ : ℝ → ℝ) (ε R α : ℝ) (hε : 0 < ε)
    (hρ : ∀ t ∈ Ioo (0:ℝ) ε, 0 ≤ ρ t)
    (hi : IntegrableOn ρ (Ioo 0 ε)) (hρ₁ : (∫ t in Ioo (0:ℝ) ε, ρ t) = 1)
    (hI : ∀ x, IntegrableOn (fun t => ρ t*g (x+t)) (Ioo 0 ε))
    (hg : Continuous g) (hDiff : ∀ x ∈ Ioo 0 (R+ε+1), DifferentiableAt ℝ g x)
    (hGrad : ∀ x ∈ Ioo 0 (R+ε+1), α ≤ deriv g x) :
    let G (x : ℝ) := ∫ t in Ioo 0 ε, ρ t*g (x+t)
    ∀ x ∈ Icc 0 R, DifferentiableAt ℝ G x → α ≤ deriv G x := by sorry
