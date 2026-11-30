-- Prove2me | Theorems.hex_23.hex_be.Thm_crossingMult_eq_zero_of_injective
-- name    : crossingMult_eq_zero_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:42.698572+00:00
-- url     : https://prove2.me/theorems/23be11ee-9184-5d7b-99a5-963f9c2de78b
-- title:
--   crossing Mult eq zero of injective: crossing Mult eq zero of injective
-- statement:
--   If `e^{iα}` is not an eigenvalue at time `t`, there is no crossing at `t`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6738-L6748
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6738-L6748

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem crossingMult_eq_zero_of_injective {U : ℝ → E →L[ℂ] E} {α t : ℝ}
    (h : ∀ y, y ≠ 0 → (U t - exp (α * I) • 1) y ≠ 0) : crossingMult U α t = 0 := by sorry
