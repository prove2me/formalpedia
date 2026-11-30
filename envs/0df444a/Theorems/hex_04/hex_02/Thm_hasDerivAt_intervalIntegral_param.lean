-- Prove2me | Theorems.hex_04.hex_02.Thm_hasDerivAt_intervalIntegral_param
-- name    : hasDerivAt_intervalIntegral_param
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:49:33.669899+00:00
-- url     : https://prove2.me/theorems/0402061c-aa1f-5b39-a805-8b295e1eaa7e
-- title:
--   has Deriv At interval Integral param: has Deriv At interval Integral param
-- statement:
--   Differentiation under the integral sign in a parameter, for integrands with jointly continuous
--   derivative.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1583-L1602
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1583-L1602

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem hasDerivAt_intervalIntegral_param {G G' : ℝ → ℝ → ℂ} {ρ₀ δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ), Continuous (G ρ))
    (hG' : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) (Icc (ρ₀ - δ) (ρ₀ + δ) ×ˢ Icc 0 (2 * π)))
    (hd : ∀ ρ ∈ Ioo (ρ₀ - δ) (ρ₀ + δ), ∀ θ, HasDerivAt (fun ρ => G ρ θ) (G' ρ θ) ρ) :
    HasDerivAt (fun ρ => ∫ θ in (0 : ℝ)..2 * π, G ρ θ) (∫ θ in (0 : ℝ)..2 * π, G' ρ₀ θ) ρ₀ := by sorry
