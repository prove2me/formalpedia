-- Prove2me | Theorems.hex_1e.hex_00.Thm_Noba2021_Bridges_compensatedSmallExponentQuadratic
-- name    : Noba2021.Bridges.compensatedSmallExponentQuadratic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:47:45.594144+00:00
-- url     : https://prove2.me/theorems/1e009375-abde-543e-953a-1c83d3919485
-- title:
--   Quadratic characteristic exponent bound for compensated bounded jumps
-- statement:
--   On bounded jump sizes near the origin the compensated complex exponential is dominated by the squared jump, yielding a bound uniform in time and Fourier argument.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.compensatedSmallExponentQuadratic (ν : Measure ℝ) (h2 : Integrable (fun z : ℝ => z^2) ν)
    (hS : ∀ᵐ z ∂ν, |z|≤1) (t : ℝ) (ht : 0 ≤ t) (ξ : ℝ) (hξ : |ξ|≤1) :
    ‖(t:ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1-((↑(ξ*z):ℂ)*Complex.I) ∂ν)‖ ≤
      t*ξ^2*(∫ z, z^2 ∂ν) := by sorry
