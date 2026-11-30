-- Prove2me | Theorems.hex_29.hex_f0.Thm_GlobalTheory_KZ_LevelRed_gamma_le_of_dvd
-- name    : GlobalTheory.KZ.LevelRed.gamma_le_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:18.366521+00:00
-- url     : https://prove2.me/theorems/29f09f4e-a899-4e07-80e7-f77e69f96a97
-- title:
--   Level Red: gamma le of dvd
-- statement:
--   The Level Red construction uses the gamma le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerPadicCompletionMapEvalDependsOnLevel.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerPadicCompletionMapEvalDependsOnLevel.lean#L11-L21

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelRed
open scoped MatrixGroups TensorProduct
open Matrix

theorem GlobalTheory.KZ.LevelRed.gamma_le_of_dvd {M M0 : ℕ} (h : M ∣ M0) :
    CongruenceSubgroup.Gamma M0 ≤ CongruenceSubgroup.Gamma M := by sorry
