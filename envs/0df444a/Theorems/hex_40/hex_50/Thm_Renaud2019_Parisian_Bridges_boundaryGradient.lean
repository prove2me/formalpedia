-- Prove2me | Theorems.hex_40.hex_50.Thm_Renaud2019_Parisian_Bridges_boundaryGradient
-- name    : Renaud2019.Parisian.Bridges.boundaryGradient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:46.13597+00:00
-- url     : https://prove2.me/theorems/4050556f-1c48-5c94-8a56-2a56b21abf8e
-- title:
--   Gradient constraint holds at the zero reserve
-- statement:
--   The right derivative at the origin of a verification-regular test is the right limit of the derivatives at positive reserves, so the positive-reserve unit slope bound extends to the boundary.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.boundaryGradient {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (hreg : VerificationRegular L f)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x) :
    ∀ x ≥ 0, 1 ≤ boundaryDeriv f x := by sorry
