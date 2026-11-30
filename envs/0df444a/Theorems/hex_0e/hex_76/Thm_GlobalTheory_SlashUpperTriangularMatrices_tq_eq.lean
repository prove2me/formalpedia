-- Prove2me | Theorems.hex_0e.hex_76.Thm_GlobalTheory_SlashUpperTriangularMatrices_tq_eq
-- name    : GlobalTheory.SlashUpperTriangularMatrices.tq_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:02.340441+00:00
-- url     : https://prove2.me/theorems/0e76b439-b758-5a54-abc6-f4fd25fcade9
-- title:
--   Slash Upper Triangular Matrices: tq eq
-- statement:
--   The Slash Upper Triangular Matrices construction uses the tq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L67-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L67-L87

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
noncomputable section
open GlobalTheory GlobalTheory.SlashUpperTriangularMatrices

theorem GlobalTheory.SlashUpperTriangularMatrices.tq_eq (k : ℤ) (q : ℕ) (σ : SL(2, ℤ)) (f : ℍ → ℂ) (hq : 0 < q) :
    TqF k q σ f = GlobalTheory.Hk.heckeT k q σ f := by sorry
