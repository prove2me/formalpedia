-- Prove2me | Theorems.hex_03.hex_de.Thm_finite_crossing_times
-- name    : finite_crossing_times
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:09.826435+00:00
-- url     : https://prove2.me/theorems/03def127-5a3b-5846-a846-5b8d744f780a
-- title:
--   finite crossing times: finite crossing times
-- statement:
--   An admissible path has only finitely many crossing times of a level `0 < α < 2π`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7154-L7173
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7154-L7173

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

theorem finite_crossing_times {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U) {α : ℝ}
    (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x}.Finite := by sorry
