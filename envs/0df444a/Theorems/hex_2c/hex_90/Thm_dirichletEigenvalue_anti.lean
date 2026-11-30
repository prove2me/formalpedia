-- Prove2me | Theorems.hex_2c.hex_90.Thm_dirichletEigenvalue_anti
-- name    : dirichletEigenvalue_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:18.697021+00:00
-- url     : https://prove2.me/theorems/2c907896-05f5-5784-9da8-8771f9bcde42
-- title:
--   dirichlet Eigenvalue anti: dirichlet Eigenvalue anti
-- statement:
--   Domain monotonicity: if `Ω ⊆ Ω'` then `λ_j(Ω') ≤ λ_j(Ω)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1808-L1812
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1808-L1812

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory

theorem dirichletEigenvalue_anti {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') (j : ℕ) :
    dirichletEigenvalue Ω' j ≤ dirichletEigenvalue Ω j := by sorry
