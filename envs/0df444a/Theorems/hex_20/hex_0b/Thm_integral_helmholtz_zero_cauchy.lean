-- Prove2me | Theorems.hex_20.hex_0b.Thm_integral_helmholtz_zero_cauchy
-- name    : integral_helmholtz_zero_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:30:40.396734+00:00
-- url     : https://prove2.me/theorems/200b8ab6-8c7b-5c6f-b7b1-a9598c843351
-- title:
--   integral helmholtz zero cauchy: integral helmholtz zero cauchy
-- statement:
--   **Green's identity for vanishing Cauchy data** on `Ω = F(r𝔻)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1477-L1548
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1477-L1548

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integral_helmholtz_zero_cauchy (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) {rs : ℝ}
    (hrs : 0 < rs) (hDU : closedBall (0 : ℂ) rs ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) {k : ℝ} {V : Set ℂ} {ψ : ℂ → ℝ} (hV : IsOpen V)
    (hVsub : F '' closedBall 0 rs ⊆ V) (hψ1 : ContDiffOn ℝ 1 ψ V)
    (hψ2 : ContDiffOn ℝ 2 ψ (F '' ball 0 rs))
    (hψH : ∀ z ∈ F '' ball 0 rs, Laplacian.laplacian ψ z + k ^ 2 * ψ z = 0)
    (hd : ∀ z ∈ F '' sphere 0 rs, ψ z = 0 ∧ fderiv ℝ ψ z = 0)
    {W' : Set ℂ} {w : ℂ → ℝ} (hW'o : IsOpen W') (hW'sub : F '' closedBall 0 rs ⊆ W')
    (hw : ContDiffOn ℝ 2 w W') :
    ∫ z in F '' ball 0 rs, ψ z * (Laplacian.laplacian w z + k ^ 2 * w z) = 0 := by sorry
