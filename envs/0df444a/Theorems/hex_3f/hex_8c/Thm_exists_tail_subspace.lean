-- Prove2me | Theorems.hex_3f.hex_8c.Thm_exists_tail_subspace
-- name    : exists_tail_subspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:36.667075+00:00
-- url     : https://prove2.me/theorems/3f8ccef5-d9d7-5b0c-bc4d-9b864381444e
-- title:
--   exists tail subspace: exists tail subspace
-- statement:
--   The exists tail subspace construction uses the exists tail subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3151-L3158
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3151-L3158

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem exists_tail_subspace {A : E →L[ℂ] E} (hA : IsPosTraceClass A) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧
      ∀ y ∈ Wᗮ, RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by sorry
