-- Prove2me | Theorems.hex_33.hex_4c.Thm_AvramDividend_Classical_levy_bounded_stopping_discounted_exp_mean_lt_one_of_psi_lt_q
-- name    : AvramDividend.Classical.levy_bounded_stopping_discounted_exp_mean_lt_one_of_psi_lt_q
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-24T09:41:38.48368+00:00
-- url     : https://prove2.me/theorems/334c4356-9cdd-448a-a9b3-456327a4b511
-- title:
--   Strict discounted Lévy exponential contraction when q exceeds the cumulant
-- statement:
--   At strictly positive horizon and q>ψ(θ), the discounted stopped Laplace identity has a strictly negative exponent. Monotonicity of exp then gives expectation strictly below one.
-- source:
--   At strictly positive horizon and q>ψ(θ), the discounted stopped Laplace identity has a strictly negative exponent. Monotonicity of exp then gives expectation strictly below one.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_e2.hex_d2.Thm_AvramDividend_Classical_levy_bounded_stopping_discounted_increment_laplace
open MeasureTheory AvramDividend.Classical
open scoped NNReal

theorem AvramDividend.Classical.levy_bounded_stopping_discounted_exp_mean_lt_one_of_psi_lt_q
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hbounded : ∀ ω, τ ω ≤ T)
    (h : ℝ≥0) (hh : 0 < h) (θ q : ℝ) (hθ : 0 ≤ θ)
    (hlt : X.ψ θ < q) :
    ∫ ω, Real.exp (-(q * (h : ℝ))) *
      Real.exp (θ * (X.X (τ ω + h) ω - X.X (τ ω) ω)) ∂P < 1 := by sorry
