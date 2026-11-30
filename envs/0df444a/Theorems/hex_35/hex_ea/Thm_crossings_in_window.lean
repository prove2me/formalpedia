-- Prove2me | Theorems.hex_35.hex_ea.Thm_crossings_in_window
-- name    : crossings_in_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:01.011172+00:00
-- url     : https://prove2.me/theorems/35ea20b0-2111-5989-92e5-55ae5b1e0d65
-- title:
--   crossings in window: crossings in window
-- statement:
--   **Crossings inside a window.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5528-L5608
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5528-L5608

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem crossings_in_window {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F}
    {tl t₀ tr α δ ε : ℝ} (h₁ : tl ≤ t₀) (h₂ : t₀ ≤ tr)
    (hVu : ∀ t ∈ Icc tl tr, V t ∈ unitary (F →L[ℂ] F)) (hVc : ContinuousOn V (Icc tl tr))
    (hVd : ∀ t ∈ Ico tl tr, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico tl tr, IsSelfAdjoint (A t))
    (hApos : ∀ t ∈ Ico tl tr, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hδ0 : 0 < δ)
    (hgapA : ∀ t ∈ Icc tl tr, ∀ y, y ≠ 0 → (V t - exp ((α + δ : ℝ) * I) • 1) y ≠ 0)
    (hgapB : ∀ θ ∈ Icc α (α + δ), ∀ y, y ≠ 0 → (V tl - exp (θ * I) • 1) y ≠ 0)
    (hgapB' : ∀ θ ∈ Icc (α - δ) α, ∀ y, y ≠ 0 → (V tr - exp (θ * I) • 1) y ≠ 0)
    (hεδ : ε ^ 2 < 2 - 2 * Real.cos δ) (Y : Submodule ℂ F)
    (hY : ∀ y ∈ Y, ‖(V t₀ - exp (α * I) • 1) y‖ ≤ ε * ‖y‖) :
    ∃ s : Finset ℝ, ↑s ⊆ Ioo tl tr ∧ (finrank ℂ Y : ℕ∞) ≤ ∑ t ∈ s, crossingMult V α t := by sorry
