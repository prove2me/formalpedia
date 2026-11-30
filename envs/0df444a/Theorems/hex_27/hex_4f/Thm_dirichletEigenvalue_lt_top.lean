-- Prove2me | Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top
-- name    : dirichletEigenvalue_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:35.642703+00:00
-- url     : https://prove2.me/theorems/274fc830-3d99-56c2-b4ab-accb8d76260c
-- title:
--   dirichlet Eigenvalue lt top: dirichlet Eigenvalue lt top
-- statement:
--   **Finiteness of Dirichlet eigenvalues.** On a nonempty open set, `λ_j(Ω) < ∞`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8032-L8211
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8032-L8211

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem dirichletEigenvalue_lt_top {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (j : ℕ) :
    dirichletEigenvalue Ω j < ⊤ := by sorry
