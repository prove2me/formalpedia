-- Prove2me | Theorems.hex_3e.hex_0e.Thm_integral_convolution_mul_helmholtz
-- name    : integral_convolution_mul_helmholtz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:49.609369+00:00
-- url     : https://prove2.me/theorems/3e0e56c9-0049-58ad-9eb3-aa94ca7ace80
-- title:
--   integral convolution mul helmholtz: integral convolution mul helmholtz
-- statement:
--   **Smoothing identity.** Pairing the smoothed density `F ⋆ χ` with a Helmholtz solution
--   multiplies the pairing of `F` by the mean value constant `∫ χ J`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4559-L4623
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4559-L4623

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_convolution_mul_helmholtz {k : ℝ} (hk : k ≠ 0) {Ω B : Set ℂ} {δ ρ1 : ℝ}
    (hρ1 : 0 < ρ1) (hρδ : ρ1 < δ) (hBb : Bornology.IsBounded B)
    (hBΩ : cthickening δ B ⊆ Ω) {F : ℂ → ℂ} (hF : Integrable F) (hFB : ∀ t ∉ B, F t = 0)
    {u : ℂ → ℂ} (hu : IsHelmholtzOn k u Ω) :
    ∫ z, (F ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) z * u z =
      (∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t) * ∫ t, F t * u t := by sorry
