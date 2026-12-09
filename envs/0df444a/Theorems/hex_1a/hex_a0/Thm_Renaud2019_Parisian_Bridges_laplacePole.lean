-- Prove2me | Theorems.hex_1a.hex_a0.Thm_Renaud2019_Parisian_Bridges_laplacePole
-- name    : Renaud2019.Parisian.Bridges.laplacePole
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:04.437762+00:00
-- url     : https://prove2.me/theorems/1aa011ba-fe82-50b3-acae-7aa64bb7a40a
-- title:
--   Unbounded scale transform near a Laplace root
-- statement:
--   Continuity of the exponent at the root and positivity of the denominator to its right make the reciprocal transform arbitrarily large.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.laplacePole (ψ W : ℝ → ℝ) (α q : ℝ)
    (hC : ContinuousWithinAt ψ (Ioi α) α) (hα : ψ α = q)
    (hDom : ∀ s > α, q < ψ s)
    (hL : ∀ s > α, (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) = (ψ s-q)⁻¹) :
    ∀ C : ℝ, ∃ s > α, C < (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) := by sorry
