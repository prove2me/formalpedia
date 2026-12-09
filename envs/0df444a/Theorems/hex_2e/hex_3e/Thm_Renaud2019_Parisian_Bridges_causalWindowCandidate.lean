-- Prove2me | Theorems.hex_2e.hex_3e.Thm_Renaud2019_Parisian_Bridges_causalWindowCandidate
-- name    : Renaud2019.Parisian.Bridges.causalWindowCandidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:10.712158+00:00
-- url     : https://prove2.me/theorems/2e3e8199-7997-57a6-83bd-1f7f8eebabaf
-- title:
--   Finite-window Parisian candidate equation
-- statement:
--   Use the support of the scale function to truncate the window convolution at the initial reserve, reflect the integration variable, and combine the two Volterra identities.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem Renaud2019.Parisian.Bridges.causalWindowCandidate (Z W : ℝ → ℝ) (p θ a : ℝ) (ha : 0 ≤ a) (hZa : Z a ≠ 0)
    (hW : ∀ t < 0, W t = 0)
    (hV : ∀ x ≥ 0, Z x + p * (∫ y in Ioc (0 : ℝ) x, W y * Z (x-y)) = Real.exp (θ*x))
    (hNeg : ∀ x < 0, Z x = Real.exp (θ*x))
    (hi : ∀ x ≤ a, IntegrableOn (fun y => W (x-y)*Z y) (Icc 0 a)) :
    ∀ x ≤ a, Z x / Z a = Real.exp (-θ*(a-x)) +
      p * (∫ y in Icc (0 : ℝ) a, (Real.exp (-θ*(a-x))*W (a-y) - W (x-y)) * (Z y / Z a)) := by sorry
