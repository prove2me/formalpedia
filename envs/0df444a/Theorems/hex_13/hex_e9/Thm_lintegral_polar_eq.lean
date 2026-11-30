-- Prove2me | Theorems.hex_13.hex_e9.Thm_lintegral_polar_eq
-- name    : lintegral_polar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:14.977004+00:00
-- url     : https://prove2.me/theorems/13e9fffa-87e7-56e4-a42c-5903d9c44c78
-- title:
--   lintegral polar eq: lintegral polar eq
-- statement:
--   Polar coordinates for nonnegative measurable functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3429-L3438
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3429-L3438

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem lintegral_polar_eq {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, F (ρ * cexp (θ * I)) =
      ∫⁻ z, F z := by sorry
