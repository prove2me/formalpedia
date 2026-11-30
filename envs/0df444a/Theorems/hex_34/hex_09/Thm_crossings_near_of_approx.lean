-- Prove2me | Theorems.hex_34.hex_09.Thm_crossings_near_of_approx
-- name    : crossings_near_of_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:34.277922+00:00
-- url     : https://prove2.me/theorems/3409ad41-5e0b-582f-9853-15021af2aa8f
-- title:
--   crossings near of approx: crossings near of approx
-- statement:
--   **Crossings near a crossing of `U`, for an approximating finite-dimensional path.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6082-L6146
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6082-L6146

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem crossings_near_of_approx {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    {V : ℝ → F →L[ℂ] F} {U L : ℝ → E →L[ℂ] E} {b ε δ h c α t₀ : ℝ}
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F))
    (hVd : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * (π ∘L L t ∘L ι))) (Icc 0 b) t)
    (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (hclose : ∀ t ∈ Icc 0 b, ‖ι ∘L V t ∘L π + (1 - ι ∘L π) - U t‖ ≤ ε)
    (hwin : Icc (t₀ - h) (t₀ + h) ⊆ Icc 0 b) (hh : 0 < h) (hδ : 0 < δ) (hεc : ε < c)
    (hεδ : ε ^ 2 < 2 - 2 * Real.cos δ)
    (hA : ∀ t ∈ Icc (t₀ - h) (t₀ + h), ∀ x, c * ‖x‖ ≤ ‖(U t - exp ((α + δ : ℝ) * I) • 1) x‖)
    (hB : ∀ θ ∈ Icc α (α + δ), ∀ x, c * ‖x‖ ≤ ‖(U (t₀ - h) - exp ((θ : ℂ) * I) • 1) x‖)
    (hB' : ∀ θ ∈ Icc (α - δ) α, ∀ x, c * ‖x‖ ≤ ‖(U (t₀ + h) - exp ((θ : ℂ) * I) • 1) x‖)
    (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀] (hK₀K : ∀ v ∈ K₀, ι (π v) = v)
    (hK₀ : ∀ v ∈ K₀, (U t₀ - exp (α * I) • 1) v = 0) :
    ∃ s : Finset ℝ, ↑s ⊆ Ioo (t₀ - h) (t₀ + h) ∧
      (finrank ℂ K₀ : ℕ∞) ≤ ∑ t ∈ s, crossingMult V α t := by sorry
