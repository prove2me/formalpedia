-- Prove2me | Theorems.hex_1e.hex_fd.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_mem_of_natDegree_le
-- name    : GlobalTheory.HeckeFamilyMatrices.SlPAct.mem_of_natDegree_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:03:20.138774+00:00
-- url     : https://prove2.me/theorems/1efd2db1-b4f1-5bf3-a32f-82ef3a3d2125
-- title:
--   Sl PAct: mem of nat Degree le
-- statement:
--   The Sl PAct construction uses the mem of nat Degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L36-L38

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct

theorem GlobalTheory.HeckeFamilyMatrices.SlPAct.mem_of_natDegree_le {w : ℕ} {q : ℂ[X]} (h : q.natDegree ≤ w) : q ∈ degreeLT ℂ (w + 1) := by sorry
