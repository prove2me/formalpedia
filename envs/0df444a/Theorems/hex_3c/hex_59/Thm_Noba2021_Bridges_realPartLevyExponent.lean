-- Prove2me | Theorems.hex_3c.hex_59.Thm_Noba2021_Bridges_realPartLevyExponent
-- name    : Noba2021.Bridges.realPartLevyExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:48:52.629528+00:00
-- url     : https://prove2.me/theorems/3c5987cf-72f1-54c1-b165-00aac8ef3673
-- title:
--   Benchmark characteristic exponent real and imaginary identities
-- statement:
--   The actual benchmark characteristic function is obtained from the triplet exponent, with explicit real and imaginary jump terms.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.realPartLevyExponent {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ Ψ : ℝ → ℂ, (∀ ξ, charFun (P.map (M.X 1)) ξ = Complex.exp (Ψ ξ)) ∧
      (∀ ξ, Integrable (fun z : ℝ => 1-Real.cos (ξ*z)) M.ν ∧
        - (Ψ ξ).re = (M.σ2 : ℝ) * ξ ^ 2 / 2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν) ∧
      (∀ ξ, |ξ| ≤ 1 → 0 ≤ -(Ψ ξ).re ∧
        -(Ψ ξ).re ≤ (M.σ2 : ℝ)/2 + 2 * ∫ z, min (1:ℝ) (z^2) ∂M.ν) ∧
      (∀ ξ, (Ψ ξ).im = M.γ*ξ + ∫ z, Real.sin (ξ*z) -
        (if |z| < 1 then ξ*z else 0) ∂M.ν) := by sorry
