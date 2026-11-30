-- Prove2me | Theorems.hex_21.hex_e4.Thm_integral_fourier_mul_schwartz
-- name    : integral_fourier_mul_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:51.575134+00:00
-- url     : https://prove2.me/theorems/21e40724-6747-5b29-aa5c-2997e97c2822
-- title:
--   integral fourier mul schwartz: integral fourier mul schwartz
-- statement:
--   The integral fourier mul schwartz construction uses the integral fourier mul schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3819-L3826
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3819-L3826

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_fourier_mul_schwartz {K : ℂ → ℂ} (hK : Integrable K) (ψ : 𝓢(ℂ, ℂ)) :
    ∫ ξ, 𝓕 K ξ * ψ ξ = ∫ x, K x * 𝓕 (ψ : ℂ → ℂ) x := by sorry
