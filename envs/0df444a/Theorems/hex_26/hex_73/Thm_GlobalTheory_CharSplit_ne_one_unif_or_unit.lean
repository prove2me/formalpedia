-- Prove2me | Theorems.hex_26.hex_73.Thm_GlobalTheory_CharSplit_ne_one_unif_or_unit
-- name    : GlobalTheory.CharSplit.ne_one_unif_or_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:58:00.590538+00:00
-- url     : https://prove2.me/theorems/2673b660-a656-5076-87db-f09dee6878ab
-- title:
--   Char Split: ne one unif or unit
-- statement:
--   The Char Split construction uses the ne one unif or unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnit.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnit.lean#L41-L51

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.CharSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CharSplit.ne_one_unif_or_unit : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ν : kˣ →* ℂˣ) (ϖ : kˣ), IsUnif ϖ → ν ≠ 1 →
    ν ϖ ≠ 1 ∨ ∃ u : kˣ, valuation k (u : k) = 1 ∧ ν u ≠ 1 := by sorry
