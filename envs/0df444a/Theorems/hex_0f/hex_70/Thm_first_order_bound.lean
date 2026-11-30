-- Prove2me | Theorems.hex_0f.hex_70.Thm_first_order_bound
-- name    : first_order_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:04.977701+00:00
-- url     : https://prove2.me/theorems/0f70e4eb-e86c-5a30-91ff-3131e2204ca1
-- title:
--   first order bound: first order bound
-- statement:
--   First-order estimate near a crossing. If `W = U₀ + σ h i U₀ L₀ + R` with `‖R‖ ≤ h ρ`,
--   `U₀ = e` on `K`, `L₀ ≥ λ` on `K`, and `z = e u` with `σ Im u ≤ 0`, then for `x₀ ∈ K`, `x₁ ∈ Kᗮ`,
--   `‖x₀‖ · h (λ ‖x₀‖ - Λ ‖x₁‖ - ρ ‖x₀ + x₁‖) ≤ ‖x₀‖ ‖(W - z)(x₀ + x₁)‖`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3491-L3577
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3491-L3577

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem first_order_bound {W U₀ L₀ : E →L[ℂ] E} (hU : U₀ ∈ unitary (E →L[ℂ] E)) {e u z : ℂ}
    (he : ‖e‖ = 1) (hz : z = e * u) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U₀ k = e • k)
    {σ h ρ lam Λ : ℝ} (hσ : σ ^ 2 = 1) (hu : σ * u.im ≤ 0)
    (hR : ‖W - U₀ - ((σ * h : ℝ) : ℂ) • (I • (U₀ * L₀))‖ ≤ h * ρ)
    (hpos : ∀ k ∈ K, lam * ‖k‖ ^ 2 ≤ RCLike.re ⟪k, L₀ k⟫_ℂ) (hΛ : ‖L₀‖ ≤ Λ) (hh : 0 ≤ h)
    {x₀ x₁ : E} (h₀ : x₀ ∈ K) (h₁ : x₁ ∈ Kᗮ) :
    ‖x₀‖ * (h * (lam * ‖x₀‖ - Λ * ‖x₁‖ - ρ * ‖x₀ + x₁‖)) ≤
      ‖x₀‖ * ‖(W - z • 1) (x₀ + x₁)‖ := by sorry
