-- Prove2me | Theorems.hex_06.hex_78.Thm_GlobalTheory_T_nebentypus_slash_intDiagTwoMatrix_levelRaise
-- name    : GlobalTheory.T.nebentypus_slash_intDiagTwoMatrix_levelRaise
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:01.482759+00:00
-- url     : https://prove2.me/theorems/067826e8-66a9-5ae4-92a6-2782da2a8e61
-- title:
--   T: nebentypus slash int Diag Two Matrix level Raise
-- statement:
--   The T construction uses the nebentypus slash int Diag Two Matrix level Raise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashIntDiagTwoMatrixLevelRaiseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashIntDiagTwoMatrixLevelRaiseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashIntDiagTwoMatrixLevelRaise
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_f0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashIntDiagTwoMatrixLevelRaiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nebentypus_slash_intDiagTwoMatrix_levelRaise : ∀ (N l : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) (B : ℍ → ℂ), 0 < l → ChiInv k N N χ B → ChiInv k N (N * l) χ (B ∣[k] toGL (dg l 1)) := by sorry
