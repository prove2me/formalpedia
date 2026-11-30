-- Prove2me | Theorems.hex_08.hex_49.Thm_GlobalTheory_Eis_Conv_Bdd_entries
-- name    : GlobalTheory.Eis.Conv.Bdd.entries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:57.408162+00:00
-- url     : https://prove2.me/theorems/0849379f-ad85-57ca-8b79-2432c30ac426
-- title:
--   Bdd: entries
-- statement:
--   The Bdd construction uses the entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L143-L147

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.Eis.Conv.Bdd.entries {m n : Type} [Finite m] [Finite n] {f : Q → Matrix m n X} (h : Bdd f) :
    ∃ K, IsCompact K ∧ ∀ q i j, f q i j ∈ K := by sorry
