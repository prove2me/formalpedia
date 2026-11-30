-- Prove2me | Theorems.hex_0d.hex_4c.Thm_GlobalTheory_HeckeFamilyMatrices_oldformLevelRaisingMatrix_det_eq_level
-- name    : GlobalTheory.HeckeFamilyMatrices.oldformLevelRaisingMatrix_det_eq_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:18.849461+00:00
-- url     : https://prove2.me/theorems/0d4c3b9d-7ae9-5e5d-b720-4b2d518221f6
-- title:
--   Hecke Family Matrices: oldform Level Raising Matrix det eq level
-- statement:
--   The Hecke Family Matrices construction uses the oldform Level Raising Matrix det eq level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L15-L16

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

theorem GlobalTheory.HeckeFamilyMatrices.oldformLevelRaisingMatrix_det_eq_level (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) : (wOld N l a b).det = l := by sorry
