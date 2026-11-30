-- Prove2me | Theorems.hex_2e.hex_2a.Thm_P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
-- name    : P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:25.116453+00:00
-- url     : https://prove2.me/theorems/2e2a9115-5fe3-5c27-a093-85ac83f4142f
-- title:
--   P2 M Global Theory Hecke Family Matrices Coset Reps mat mul  335920cdf740: P2 M Global Theory Hecke Family Matrices Coset Reps mat mul  335920cdf740
-- statement:
--   The P2 M Global Theory Hecke Family Matrices Coset Reps mat mul  335920cdf740 construction uses the P2 M Global Theory Hecke Family Matrices Coset Reps mat mul  335920cdf740 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L214-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeDoubleCosetRepsGammaOneGammaZeroLevel.lean#L214-L214

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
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
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix

theorem P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740 (a b : SL(2, ℤ)) : mat (a * b) = mat a * mat b := by sorry

alias «GlobalTheory».«HeckeFamilyMatrices».«CosetReps».«mat_mul'» := P2M_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_mul__335920cdf740
