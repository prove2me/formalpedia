-- Prove2me | Theorems.hex_40.hex_7b.Thm_integral_exp_mul_deriv_of_periodic
-- name    : integral_exp_mul_deriv_of_periodic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:01:28.75208+00:00
-- url     : https://prove2.me/theorems/407b3079-b559-5426-8e4b-3a0b55e16c69
-- title:
--   integral exp mul deriv of periodic: integral exp mul deriv of periodic
-- statement:
--   Integration by parts against `e^{-inθ}` for a `2π`-periodic function.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1605-L1624
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1605-L1624

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_exp_mul_deriv_of_periodic {F F' : ℝ → ℂ} (hF : ∀ θ, HasDerivAt F (F' θ) θ)
    (hF' : Continuous F') (hper : F (2 * π) = F 0) (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F' θ =
      n * I * ∫ θ in (0 : ℝ)..2 * π, cexp (-(n * θ * I)) * F θ := by sorry
