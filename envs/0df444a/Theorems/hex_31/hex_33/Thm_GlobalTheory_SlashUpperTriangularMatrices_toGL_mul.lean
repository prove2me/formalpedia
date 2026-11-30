-- Prove2me | Theorems.hex_31.hex_33.Thm_GlobalTheory_SlashUpperTriangularMatrices_toGL_mul
-- name    : GlobalTheory.SlashUpperTriangularMatrices.toGL_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:03.506542+00:00
-- url     : https://prove2.me/theorems/3133071f-3554-5185-a703-d2bead9281ae
-- title:
--   Slash Upper Triangular Matrices: to GL mul
-- statement:
--   The Slash Upper Triangular Matrices construction uses the to GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L61-L65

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

theorem GlobalTheory.SlashUpperTriangularMatrices.toGL_mul (g h : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    toGL (g * h) = toGL g * toGL h := by sorry
