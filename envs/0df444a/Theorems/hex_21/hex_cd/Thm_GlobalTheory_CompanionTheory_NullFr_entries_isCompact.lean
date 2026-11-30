-- Prove2me | Theorems.hex_21.hex_cd.Thm_GlobalTheory_CompanionTheory_NullFr_entries_isCompact
-- name    : GlobalTheory.CompanionTheory.NullFr.entries_isCompact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:31.426923+00:00
-- url     : https://prove2.me/theorems/21cdb3fb-cec4-466b-a3b5-596706546c32
-- title:
--   Null Fr: entries is Compact
-- statement:
--   The Null Fr construction uses the entries is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PieceMeasureLtTop.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PieceMeasureLtTop.lean#L8-L17

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_a7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PieceMeasureLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr

theorem GlobalTheory.CompanionTheory.NullFr.entries_isCompact {A : Type} [TopologicalSpace A] {m n : ℕ} {C : Set A} (hC : IsCompact C) :
    IsCompact {M : Matrix (Fin m) (Fin n) A | ∀ p q, M p q ∈ C} := by sorry
