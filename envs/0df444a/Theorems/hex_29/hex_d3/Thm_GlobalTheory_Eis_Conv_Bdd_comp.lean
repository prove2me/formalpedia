-- Prove2me | Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
-- name    : GlobalTheory.Eis.Conv.Bdd.comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:12.552955+00:00
-- url     : https://prove2.me/theorems/29d31bd8-376e-5953-8597-df22c6ddb6a6
-- title:
--   Bdd: comp
-- statement:
--   The Bdd construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L131-L132

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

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

theorem GlobalTheory.Eis.Conv.Bdd.comp {f : Q → X} (h : Bdd f) {Q' : Type} (r : Q' → Q) : Bdd fun q => f (r q) := by sorry
