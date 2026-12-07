-- Prove2me | Theorems.hex_28.hex_42.Thm_Kyprianou_Ch10_Grey_tilted_population_immigration_laplace_positive
-- name    : Kyprianou.Ch10.Grey.tilted_population_immigration_laplace_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:31:26.237548+00:00
-- url     : https://prove2.me/theorems/2842ccbd-d606-5808-b1ce-5b9623d52436
-- title:
--   The finite-time size-biased Laplace transform has the immigration exponent
-- statement:
--   The actual cumulant derivative is the weighted first moment normalized by the original Laplace factor. Separate the positive flow and integrate the logarithmic derivative; the density normalization subtracts the origin slope from the immigration integrand.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.tilted_population_immigration_laplace_positive {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (hψp : ∀ r : Time, 0 < r → 0 < Mechanism.psi T r)
    (x t θ : Time) (hx : 0 < x) (hθ : 0 < θ) :
    let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
    (∫⁻ w, expNegMass θ (Y.process t w) ∂ (Y.law x).withDensity (populationDensity Y ρ x t)) =
      ENNReal.ofReal (Real.exp (-(u (t : ℝ) θ * (x : ℝ))) *
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), (deriv ψ) (u s θ) - ρ))) := by sorry
