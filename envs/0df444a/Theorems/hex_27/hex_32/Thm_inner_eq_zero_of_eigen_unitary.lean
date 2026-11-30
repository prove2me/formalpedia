-- Prove2me | Theorems.hex_27.hex_32.Thm_inner_eq_zero_of_eigen_unitary
-- name    : inner_eq_zero_of_eigen_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:00.315406+00:00
-- url     : https://prove2.me/theorems/27325fb5-fd35-5b47-8fbc-76291068867f
-- title:
--   inner eq zero of eigen unitary: inner eq zero of eigen unitary
-- statement:
--   Eigenvectors of a unitary operator for distinct eigenvalues of modulus one are
--   orthogonal.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7063-L7082
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7063-L7082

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

theorem inner_eq_zero_of_eigen_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    {a c : ℂ} (ha : ‖a‖ = 1) (hac : a ≠ c) {x y : E} (hx : U x = a • x) (hy : U y = c • y) :
    ⟪x, y⟫_ℂ = 0 := by sorry
