-- Prove2me | Theorems.hex_1f.hex_a9.Thm_integral_radial_mul_helmholtz
-- name    : integral_radial_mul_helmholtz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:14.36494+00:00
-- url     : https://prove2.me/theorems/1fa93d55-1567-5318-98d7-0cbf0e158fe6
-- title:
--   integral radial mul helmholtz: integral radial mul helmholtz
-- statement:
--   **Mean value property against radial weights.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3223-L3248
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3223-L3248

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_radial_mul_helmholtz {k : ℝ} (hk : k ≠ 0) {u : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (hu : IsHelmholtzOn k u (ball x R)) {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 : ℝ}
    (hρR : ρ1 < R) (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) :
    ∫ y, (χ0 ‖y‖ : ℂ) * u (x + y) = u x * ∫ y, (χ0 ‖y‖ : ℂ) * fbWave k 0 y := by sorry
