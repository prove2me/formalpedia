-- Prove2me | Theorems.hex_0f.hex_ed.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_cop
-- name    : GlobalTheory.HeckeFamilyMatrices.TrOld.cop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:04:39.781123+00:00
-- url     : https://prove2.me/theorems/0fed92f7-70ba-59b6-9204-70f915d5fe04
-- title:
--   Tr Old: cop
-- statement:
--   The Tr Old construction uses the cop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L60-L60

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
include h

theorem GlobalTheory.HeckeFamilyMatrices.TrOld.cop : IsCoprime (N : ℤ) (l : ℤ) := by sorry
