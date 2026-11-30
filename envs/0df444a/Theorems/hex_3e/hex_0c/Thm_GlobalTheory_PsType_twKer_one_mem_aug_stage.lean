-- Prove2me | Theorems.hex_3e.hex_0c.Thm_GlobalTheory_PsType_twKer_one_mem_aug_stage
-- name    : GlobalTheory.PsType.twKer_one_mem_aug_stage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:51.644186+00:00
-- url     : https://prove2.me/theorems/3e0cafbd-d3d7-4624-9622-643b7162e1c9
-- title:
--   Ps Type: tw Ker one mem aug stage
-- statement:
--   The Ps Type construction uses the tw Ker one mem aug stage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelMemTwistedSpanFiniteStage.lean#L6-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedJacquetKernelMemTwistedSpanFiniteStage.lean#L6-L27

import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedJacquetKernelMemTwistedSpanFiniteStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.twKer_one_mem_aug_stage : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (U : Subgroup G) (N : ℕ → Set G), Monotone N →
    (∀ y ∈ U, ∃ m, y ∈ N m) → ∀ v ∈ twKer π U 1, ∃ m, v ∈ aug π (N m) (fun _ => 1) := by sorry
