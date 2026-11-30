-- Prove2me | Theorems.hex_43.hex_cf.Thm_helmholtz_polar
-- name    : helmholtz_polar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:05.977462+00:00
-- url     : https://prove2.me/theorems/43cf739a-766f-5be2-93b6-33a43b28e890
-- title:
--   helmholtz polar: helmholtz polar
-- statement:
--   Pointwise polar form of the Helmholtz equation:
--   `ρ² ∂²_ρ g + ∂²_θ g + ρ ∂_ρ g + k² ρ² g = 0` at `z = ρ e^{iθ}`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1684-L1705
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1684-L1705

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem helmholtz_polar (hψ : IsHelmholtzOn k ψ (ball 0 R)) {ρ : ℝ} (θ : ℝ) (hρ : |ρ| < R) :
    let z := (ρ : ℂ) * cexp (θ * I)
    let e := cexp (θ * I)
    (ρ : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ψ) z e e +
      (fderiv ℝ (fderiv ℝ ψ) z (z * I) (z * I) + fderiv ℝ ψ z (z * I * I)) +
      ρ * fderiv ℝ ψ z e + (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * ψ z = 0 := by sorry
