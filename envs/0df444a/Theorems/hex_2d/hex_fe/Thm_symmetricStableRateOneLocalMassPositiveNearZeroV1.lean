-- Prove2me | Theorems.hex_2d.hex_fe.Thm_symmetricStableRateOneLocalMassPositiveNearZeroV1
-- name    : symmetricStableRateOneLocalMassPositiveNearZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:56.975044+00:00
-- url     : https://prove2.me/theorems/2dfee96d-12bb-540e-9b36-214aeb38a2f6
-- title:
--   Positive scaled local mass near zero in the symmetric-stable rate-one resolvent
-- statement:
--   A symmetric-stable rate-one resolvent law has scaled masses of shrinking intervals bounded below by a positive constant for every center sufficiently close to zero. Fourier inversion of normalized translated tents gives a cosine integral; dominated convergence removes the tent multiplier, and the limiting integral is continuous and strictly positive at zero.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(v), Fourier analysis for positive point-hit probabilities.

import Mathlib
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology FourierTransform
set_option autoImplicit false

theorem symmetricStableRateOneLocalMassPositiveNearZeroV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (α c : ℝ) (hα : 1 < α) (hc : 0 < c)
    (hChar : ∀ θ : ℝ, charFun M θ = (((1+c*|θ|^α)⁻¹:ℝ):ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo (-ε) ε, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal δ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) *
        M (Icc (x-((2:ℝ)^(n+1))⁻¹) (x+((2:ℝ)^(n+1))⁻¹)) := by sorry
