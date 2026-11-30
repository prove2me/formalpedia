-- Prove2me | Theorems.hex_06.hex_fd.Thm_P2M_GlobalTheory_SmGL_MultiIrr_isIrreducible_ind_Lower_fadf1cb588da
-- name    : P2M_GlobalTheory_SmGL_MultiIrr_isIrreducible_ind_Lower_fadf1cb588da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:09:01.907454+00:00
-- url     : https://prove2.me/theorems/06fd35be-9d42-4a09-8dd1-6d1980b00c06
-- title:
--   P2 M Global Theory Sm GL Multi Irr is Irreducible ind Lower fadf1cb588da: P2 M Global Theory Sm GL Multi Irr is Irreducible ind Lower fadf1cb588da
-- statement:
--   The P2 M Global Theory Sm GL Multi Irr is Irreducible ind Lower fadf1cb588da construction uses the P2 M Global Theory Sm GL Multi Irr is Irreducible ind Lower fadf1cb588da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleIffOfLinearEquiv.lean#L341-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsIrreducibleIffOfLinearEquiv.lean#L341-L354

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b n a' b' n' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype n'] [DecidableEq n']
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

theorem P2M_GlobalTheory_SmGL_MultiIrr_isIrreducible_ind_Lower_fadf1cb588da (H : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (e : a ⊕ b ≃ n)
    {π₁ : Representation ℂ (GL a k) V} {π₂ : Representation ℂ (GL b k) W}
    (s₁ : IsSmooth π₁) (i₁ : π₁.IsIrreducible) (u₁ : IsUnitarisable π₁)
    (s₂ : IsSmooth π₂) (i₂ : π₂.IsIrreducible) (u₂ : IsUnitarisable π₂) :
    (ind₂Lower e (extTensor π₁ π₂)).IsIrreducible := by sorry

alias «GlobalTheory».«SmGL».«MultiIrr».«isIrreducible_ind₂Lower» := P2M_GlobalTheory_SmGL_MultiIrr_isIrreducible_ind_Lower_fadf1cb588da
