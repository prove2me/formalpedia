-- Prove2me | Theorems.hex_41.hex_ce.Thm_GlobalTheory_HeckeFamilyMatrices_wSqOld_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.wSqOld_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:47.891344+00:00
-- url     : https://prove2.me/theorems/41ce106e-8fe3-5ffe-adf7-a17e68bbbf08
-- title:
--   Hecke Family Matrices: w Sq Old mem
-- statement:
--   The Hecke Family Matrices construction uses the w Sq Old mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L24-L29

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformLevelRaisingSlashSlashNebentypus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.wSqOld_mem (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) :
    wSqOld N l a b h ∈ Gamma0 (N * l) := by sorry
