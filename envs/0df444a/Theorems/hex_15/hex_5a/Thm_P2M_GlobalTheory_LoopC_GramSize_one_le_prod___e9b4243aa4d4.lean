-- Prove2me | Theorems.hex_15.hex_5a.Thm_P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
-- name    : P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:31:00.367198+00:00
-- url     : https://prove2.me/theorems/155a282c-7615-54b5-bca3-0210bb1d67b2
-- title:
--   P2 M Global Theory Loop C Gram Size one le prod   e9b4243aa4d4: P2 M Global Theory Loop C Gram Size one le prod   e9b4243aa4d4
-- statement:
--   The P2 M Global Theory Loop C Gram Size one le prod   e9b4243aa4d4 construction uses the P2 M Global Theory Loop C Gram Size one le prod   e9b4243aa4d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L288-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L288-L289

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize

theorem P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4 {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by sorry

alias «GlobalTheory».«LoopC».«GramSize».«one_le_prod''» := P2M_GlobalTheory_LoopC_GramSize_one_le_prod___e9b4243aa4d4
