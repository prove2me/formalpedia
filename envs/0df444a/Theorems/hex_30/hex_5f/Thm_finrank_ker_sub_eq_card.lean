-- Prove2me | Theorems.hex_30.hex_5f.Thm_finrank_ker_sub_eq_card
-- name    : finrank_ker_sub_eq_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:33.626536+00:00
-- url     : https://prove2.me/theorems/305ffe1a-964c-5d90-8d4a-41d211931d91
-- title:
--   finrank ker sub eq card: finrank ker sub eq card
-- statement:
--   The dimension of an eigenspace, computed in an orthonormal eigenbasis.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5168-L5208
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5168-L5208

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
omit [FiniteDimensional ℂ F]

theorem finrank_ker_sub_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ F) (T : F →L[ℂ] F) (z : ι → ℂ) (he : ∀ k, T (e k) = z k • e k)
    (c : ℂ) :
    finrank ℂ (LinearMap.ker ((T - c • 1 : F →L[ℂ] F) : F →ₗ[ℂ] F)) =
      (Finset.univ.filter (fun k => z k = c)).card := by sorry
