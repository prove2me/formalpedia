-- Prove2me | Theorems.hex_21.hex_0f.Thm_GlobalTheory_HeckeFamilyMatrices_ulFam_det
-- name    : GlobalTheory.HeckeFamilyMatrices.ulFam_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:55.395489+00:00
-- url     : https://prove2.me/theorems/210fa55d-c04f-5093-917e-407816da2479
-- title:
--   Hecke Family Matrices: ul Fam det
-- statement:
--   The Hecke Family Matrices construction uses the ul Fam det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L116-L118

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.ulFam_det (l : ℕ) (hl : 0 < l) (j : Fin l) : 0 < (ulFam l j).det := by sorry
