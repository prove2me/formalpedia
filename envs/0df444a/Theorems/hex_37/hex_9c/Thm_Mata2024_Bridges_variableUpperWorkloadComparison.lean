-- Prove2me | Theorems.hex_37.hex_9c.Thm_Mata2024_Bridges_variableUpperWorkloadComparison
-- name    : Mata2024.Bridges.variableUpperWorkloadComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:31.146414+00:00
-- url     : https://prove2.me/theorems/379c7e78-0cb7-59c1-8d5c-b1530afedbed
-- title:
--   Comparison for time-dependent upper barriers
-- statement:
--   Two reserve paths with the same input and upper band preserve the initial order by their regulator contact conditions.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.variableUpperWorkloadComparison (y a : ℝ → ℝ) (c : ℝ)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h0 : R₁ c + L₂ c ≤ R₂ c + L₁ c)
    (h1 : ∀ t, y t - L₁ t + R₁ t ∈ Icc 0 (a t))
    (h2 : ∀ t, y t - L₂ t + R₂ t ∈ Icc 0 (a t))
    (hR₁ : R₁.measure {t | 0 < y t - L₁ t + R₁ t} = 0)
    (hL₂ : L₂.measure {t | y t - L₂ t + R₂ t < a t} = 0) :
    ∀ t ≥ c, y t - L₁ t + R₁ t ≤ y t - L₂ t + R₂ t := by sorry
