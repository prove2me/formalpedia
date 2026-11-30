-- Prove2me | Theorems.hex_00.hex_1e.Thm_exists_weak_dirichlet_eigenfunctions
-- name    : exists_weak_dirichlet_eigenfunctions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:31:00.644104+00:00
-- url     : https://prove2.me/theorems/001e8b3d-5ca0-52b7-b69b-12c4b66a4cf4
-- title:
--   exists weak dirichlet eigenfunctions: exists weak dirichlet eigenfunctions
-- statement:
--   **Weak eigenfunctions.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1677-L1711
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1677-L1711

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem exists_weak_dirichlet_eigenfunctions (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2)) :
    ∃ u : Fin J.card → ℂ → ℝ, (∀ i, MemLp (u i) 2 (volume.restrict (F '' ball 0 rs))) ∧
      (∀ i, WeakDirichletHelmholtz F rs k (u i)) ∧
      ∀ c : Fin J.card → ℝ,
        (fun z => ∑ i, c i * u i z) =ᵐ[volume.restrict (F '' ball 0 rs)] 0 → c = 0 := by sorry
