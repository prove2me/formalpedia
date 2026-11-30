-- Prove2me | Theorems.hex_18.hex_0d.Thm_dirichlet_eigenfunctions_boundary
-- name    : dirichlet_eigenfunctions_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:33:43.338658+00:00
-- url     : https://prove2.me/theorems/180d3d18-ef9b-57e9-860e-81e50b424e36
-- title:
--   dirichlet eigenfunctions boundary: dirichlet eigenfunctions boundary
-- statement:
--   **Regular Dirichlet eigenfunctions.** If `k² = λ_j(F(r_*𝔻))` for every
--   `j` in a finite set `J` of indices `≥ 1`, there are `#J` eigenfunctions `φ_i` which solve the
--   Helmholtz equation in `Ω_{r_*} = F(r_*𝔻)`, vanish on `∂Ω_{r_*} = F(r_* 𝕋)`, are `C¹` on a
--   neighbourhood of `∂Ω_{r_*}` (after odd reflection across the analytic boundary curve), and whose
--   normal derivatives on `∂Ω_{r_*}` are linearly independent.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1951-L1961
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1951-L1961

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem dirichlet_eigenfunctions_boundary (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ (V : Set ℂ) (φ : Fin J.card → ℂ → ℂ), IsOpen V ∧ F '' sphere 0 rs ⊆ V ∧
      (∀ i, ContDiffOn ℝ 1 (φ i) V) ∧
      (∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) ∧
      (∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0) ∧
      ∀ c : Fin J.card → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0 := by sorry
