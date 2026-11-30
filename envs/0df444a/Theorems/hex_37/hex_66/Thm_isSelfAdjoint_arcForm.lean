-- Prove2me | Theorems.hex_37.hex_66.Thm_isSelfAdjoint_arcForm
-- name    : isSelfAdjoint_arcForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:49.566463+00:00
-- url     : https://prove2.me/theorems/376686c8-8b28-5e99-84e3-c41087963258
-- title:
--   is Self Adjoint arc Form: is Self Adjoint arc Form
-- statement:
--   The is Self Adjoint arc Form construction uses the is Self Adjoint arc Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8555-L8560
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8555-L8560

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isSelfAdjoint_arcForm (U : E →L[ℂ] E) (c : ℝ) : IsSelfAdjoint (arcForm U c) := by sorry
