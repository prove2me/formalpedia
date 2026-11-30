-- Prove2me | Theorems.hex_02.hex_e4.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_some_11
-- name    : GlobalTheory.HeckeFamilyMatrices.TrOld.rep_some_11
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:48.508136+00:00
-- url     : https://prove2.me/theorems/02e45670-75d0-57ef-afe6-dd5e34aeb85e
-- title:
--   Tr Old: rep some 11
-- statement:
--   The Tr Old construction uses the rep some 11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L38-L38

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

theorem GlobalTheory.HeckeFamilyMatrices.TrOld.rep_some_11 (j : Fin l) : mat (rep N l a b h (some j)) 1 1 = (N : ℤ) * (j : ℕ) + l * b := by sorry
