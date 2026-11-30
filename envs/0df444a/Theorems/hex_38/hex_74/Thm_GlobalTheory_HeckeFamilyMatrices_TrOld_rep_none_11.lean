-- Prove2me | Theorems.hex_38.hex_74.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_11
-- name    : GlobalTheory.HeckeFamilyMatrices.TrOld.rep_none_11
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:23.301019+00:00
-- url     : https://prove2.me/theorems/38744b87-c981-5908-83ac-7fec04edb8cc
-- title:
--   Tr Old: rep none 11
-- statement:
--   The Tr Old construction uses the rep none 11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L36-L36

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

theorem GlobalTheory.HeckeFamilyMatrices.TrOld.rep_none_11 : mat (rep N l a b h none) 1 1 = 1 := by sorry
