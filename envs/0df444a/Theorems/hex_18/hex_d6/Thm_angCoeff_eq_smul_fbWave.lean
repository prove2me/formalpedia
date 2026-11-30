-- Prove2me | Theorems.hex_18.hex_d6.Thm_angCoeff_eq_smul_fbWave
-- name    : angCoeff_eq_smul_fbWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:06:32.173571+00:00
-- url     : https://prove2.me/theorems/18d681ce-66d6-5e6b-86c3-2dae529e0302
-- title:
--   ang Coeff eq smul fb Wave: ang Coeff eq smul fb Wave
-- statement:
--   **Fourier–Bessel structure of Helmholtz solutions.** For a solution of the Helmholtz equation
--   on `B(0, R)` and each `n`, the angular coefficient `angCoeff ψ n` is a constant multiple of
--   `ρ ↦ fbWave k n ρ` on `(0, R)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2120-L2151
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2120-L2151

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem angCoeff_eq_smul_fbWave {k R : ℝ} (hk : k ≠ 0) {ψ : ℂ → ℂ}
    (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) (hR : 0 < R) :
    ∃ c : ℂ, ∀ ρ ∈ Ioo 0 R, angCoeff ψ n ρ = c * fbWave k n ρ := by sorry
