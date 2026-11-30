-- Prove2me | Theorems.hex_39.hex_d3.Thm_crossingMult_eq_card
-- name    : crossingMult_eq_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:12:36.659901+00:00
-- url     : https://prove2.me/theorems/39d3309e-6a21-5888-864a-da0e6d497982
-- title:
--   crossing Mult eq card: crossing Mult eq card
-- statement:
--   The crossing multiplicity computed from an eigenbasis.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5211-L5221
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5211-L5221

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem crossingMult_eq_card {n : ℕ} {V : ℝ → F →L[ℂ] F} {α t : ℝ}
    (e : OrthonormalBasis (Fin n) ℂ F) (lam : Fin n → ℝ)
    (he : ∀ k, V t (e k) = exp (lam k * I) • e k) :
    crossingMult V α t =
      ((Finset.univ.filter fun k => exp (lam k * I) = exp (α * I)).card : ℕ∞) := by sorry
