-- Prove2me | Theorems.hex_3a.hex_ea.Thm_GlobalTheory_PsType_eig_eq_zero_of_mem_aug_of_not_intertwine
-- name    : GlobalTheory.PsType.eig_eq_zero_of_mem_aug_of_not_intertwine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:31.578371+00:00
-- url     : https://prove2.me/theorems/3aea48fa-7436-5c26-bd40-9d35c92224c1
-- title:
--   Ps Type: eig eq zero of mem aug of not intertwine
-- statement:
--   The Ps Type construction uses the eig eq zero of mem aug of not intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigEqZeroOfMemAugOfNotIntertwine.lean#L23-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigEqZeroOfMemAugOfNotIntertwine.lean#L23-L48

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAverageTwistedSpanEqZeroStatement
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterEigenspaceIsComplPrincipalSeriesTwistedStatement
import Definitions.hex_fa.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwine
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

theorem GlobalTheory.PsType.eig_eq_zero_of_mem_aug_of_not_intertwine : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (J N : Set G) (θ : G → ℂ), Datum J θ →
    Datum N (fun _ => 1) → (∀ y ∈ N, (y ∈ J ∧ θ y = 1) ∨ ∃ j ∈ J, y * j * y⁻¹ ∈ J ∧ θ j ≠ θ (y * j * y⁻¹)) →
    ∀ u ∈ aug π N (fun _ => 1), IsEig π J θ u → u = 0 := by sorry
