-- Prove2me | Theorems.hex_07.hex_b0.Thm_norm_isometry_apply
-- name    : norm_isometry_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:17.131768+00:00
-- url     : https://prove2.me/theorems/07b0bbb7-884f-54e5-9f8a-ff52d62e7427
-- title:
--   norm isometry apply: norm isometry apply
-- statement:
--   `ι` is an isometry when `π ι = 1` and `π` is the adjoint of `ι`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6012-L6018
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6012-L6018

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

theorem norm_isometry_apply {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x) (y : F) :
    ‖ι y‖ = ‖y‖ := by sorry
