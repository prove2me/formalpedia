-- Prove2me | Theorems.hex_47.hex_da.Thm_helmholtz_eq_convolution
-- name    : helmholtz_eq_convolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:14.084895+00:00
-- url     : https://prove2.me/theorems/47dae828-8958-5ccc-b081-0bd9a1c441bc
-- title:
--   helmholtz eq convolution: helmholtz eq convolution
-- statement:
--   Convolution representation: near `x`, `c u = ũ ⋆ χ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4353-L4384
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4353-L4384

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmholtz_eq_convolution {k : ℝ} (hk : k ≠ 0) {u : ℂ → ℂ} {x : ℂ} {δ ρ1 : ℝ}
    (hu : IsHelmholtzOn k u (ball x δ)) (hρ1 : 0 < ρ1) (hρ1δ : ρ1 ≤ δ / 4) {y : ℂ}
    (hy : y ∈ ball x (δ / 4)) :
    (truncDisk u x (δ / 2) ⋆[ContinuousLinearMap.mul ℝ ℂ] fun t => (rungeBump ρ1 t : ℂ)) y =
      (∫ t, (rungeBump ρ1 t : ℂ) * fbWave k 0 t) * u y := by sorry
