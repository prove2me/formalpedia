-- Prove2me | Theorems.hex_00.hex_e2.Thm_LoeffenRenaud2010_Bridges_esscher_exit_deficit_right_derivative
-- name    : LoeffenRenaud2010.Bridges.esscher_exit_deficit_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:46.954956+00:00
-- url     : https://prove2.me/theorems/00e2c4d0-27ab-5735-ab87-0b9b4b12775b
-- title:
--   Right derivative at zero of the Esscher lower-exit transform
-- statement:
--   Differentiate the exponential term, weighted scale integral and quotient by the scale root. This gives the analytic coefficient in the Appendix discounted deficit formula.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.esscher_exit_deficit_right_derivative (ψ J : ℝ → ℝ) (x q φ μ I B W : ℝ)
    (hφ : φ ≠ 0) (hψ0 : ψ 0 = 0) (hJ0 : J 0 = I)
    (hψ : HasDerivWithinAt ψ μ (Ici 0) 0)
    (hJ : HasDerivWithinAt J B (Ici 0) 0) :
    HasDerivWithinAt
      (fun θ : ℝ => Real.exp (θ * x) + (q - ψ θ) * J θ - (q - ψ θ) / (φ - θ) * W)
      (x - μ * I + q * B - (q - φ * μ) / φ ^ 2 * W) (Ici 0) 0 := by
  sorry
