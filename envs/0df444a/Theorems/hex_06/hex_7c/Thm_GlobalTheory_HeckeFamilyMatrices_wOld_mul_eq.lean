-- Prove2me | Theorems.hex_06.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_wOld_mul_eq
-- name    : GlobalTheory.HeckeFamilyMatrices.wOld_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:29.482632+00:00
-- url     : https://prove2.me/theorems/067cbfaf-c6b8-5c78-8222-b7c6bb09f86b
-- title:
--   Hecke Family Matrices: w Old mul eq
-- statement:
--   The Hecke Family Matrices construction uses the w Old mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashOldformLevelRaisingMatrix.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusSlashOldformLevelRaisingMatrix.lean#L17-L26

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashOldformLevelRaisingMatrix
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.wOld_mul_eq (N l : ℕ) (a b p q t s : ℤ) (hab : (l : ℤ) * b - N * a = 1) :
    wOld N l a b * !![p, q; (N : ℤ) * l * t, s] = wConjMat N l a b p q t s * wOld N l a b := by sorry
