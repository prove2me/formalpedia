-- Prove2me | Theorems.hex_2b.hex_78.Thm_IsAdmissiblePath_isCompactOperator
-- name    : IsAdmissiblePath.isCompactOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:34:54.917544+00:00
-- url     : https://prove2.me/theorems/2b786491-ec4f-42f7-9bfe-51f5c17a0851
-- title:
--   Is Admissible Path: is Compact Operator
-- statement:
--   `U(t) - 1` is a compact operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5894-L5928
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5894-L5928

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}

theorem IsAdmissiblePath.isCompactOperator (hU : IsAdmissiblePath b U) {t : ℝ} (ht : t ∈ Icc 0 b) :
    IsCompactOperator ((U t - 1 : E →L[ℂ] E) : E → E) := by sorry
