-- Prove2me | Theorems.hex_0f.hex_ce.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsScale
-- name    : Renaud2019.Parisian.Bridges.exponentialClaimsScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:58:46.948363+00:00
-- url     : https://prove2.me/theorems/0fcece45-fa18-53e0-9314-3035f6d68420
-- title:
--   Zero-discount scale for exponential claims
-- statement:
--   The claimed sum of a constant and a decaying exponential matches the Laplace transform, and right continuity identifies the boundary value.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.exponentialClaimsScale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕)
    (d lam μ : ℝ) (hmodel : ExponentialClaims L d lam μ)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) :
    let k := μ-lam/d
    ∀ x ≥ 0, W x = μ/(d*k)-lam/(d^2*k)*Real.exp (-k*x) := by sorry
