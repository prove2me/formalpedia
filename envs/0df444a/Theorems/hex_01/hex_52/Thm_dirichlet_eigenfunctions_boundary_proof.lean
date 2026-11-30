-- Prove2me | Theorems.hex_01.hex_52.Thm_dirichlet_eigenfunctions_boundary_proof
-- name    : dirichlet_eigenfunctions_boundary_proof
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:33:26.757338+00:00
-- url     : https://prove2.me/theorems/0152d7bf-53df-50cb-be68-6587b37b44bc
-- title:
--   dirichlet eigenfunctions boundary proof: dirichlet eigenfunctions boundary proof
-- statement:
--   **Regular Dirichlet eigenfunctions** (proof of `dirichlet_eigenfunctions_boundary`).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1797-L1935
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1797-L1935

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem dirichlet_eigenfunctions_boundary_proof (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ (V : Set ℂ) (φ : Fin J.card → ℂ → ℂ), IsOpen V ∧ F '' sphere 0 rs ⊆ V ∧
      (∀ i, ContDiffOn ℝ 1 (φ i) V) ∧
      (∀ i, IsHelmholtzOn k (φ i) (F '' ball 0 rs)) ∧
      (∀ i, ∀ z ∈ F '' sphere 0 rs, φ i z = 0) ∧
      ∀ c : Fin J.card → ℂ, c ≠ 0 → ∃ θ ∈ Icc (0 : ℝ) (2 * π),
        fderiv ℝ (fun z => ∑ i, c i * φ i z) (F (rs * exp (θ * I))) (-I * dAng F rs θ) ≠ 0 := by sorry
