-- Prove2me | Theorems.hex_2b.hex_95.Thm_GlobalTheory_BadShare_CoDiag_rk_eq_of_conj
-- name    : GlobalTheory.BadShare.CoDiag.rk_eq_of_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:34:46.963801+00:00
-- url     : https://prove2.me/theorems/2b956ad3-4546-4bac-b501-8a62b6158e8d
-- title:
--   Co Diag: rk eq of conj
-- statement:
--   The Co Diag construction uses the rk eq of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean#L8-L24

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag

theorem GlobalTheory.BadShare.CoDiag.rk_eq_of_conj {G : Type} [Group G] [Fintype G] {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ G M) (e e' : G → ℂ) (t : G) (h : ∀ u, e' (t * u * t⁻¹) = e u) :
    rk ρ e = rk ρ e' := by sorry
