-- Prove2me | Theorems.hex_16.hex_15.Thm_apply_ne_zero_of_approx
-- name    : apply_ne_zero_of_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:29:21.02849+00:00
-- url     : https://prove2.me/theorems/16155432-7163-533d-9a55-8d7bf1dd7e35
-- title:
--   apply ne zero of approx: apply ne zero of approx
-- statement:
--   A lower bound for `U - z` beyond the approximation error rules out the eigenvalue `z`
--   for `V`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6067-L6079
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6067-L6079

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
omit [CompleteSpace E] [FiniteDimensional ℂ F]

theorem apply_ne_zero_of_approx {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    (V : F →L[ℂ] F) (U : E →L[ℂ] E) {ε c : ℝ}
    (h : ‖ι ∘L V ∘L π + (1 - ι ∘L π) - U‖ ≤ ε)
    (hεc : ε < c) {z : ℂ} (hU : ∀ x, c * ‖x‖ ≤ ‖(U - z • 1) x‖) (y : F) (hy : y ≠ 0) :
    (V - z • 1) y ≠ 0 := by sorry
