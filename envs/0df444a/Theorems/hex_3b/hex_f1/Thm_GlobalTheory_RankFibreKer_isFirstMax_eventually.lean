-- Prove2me | Theorems.hex_3b.hex_f1.Thm_GlobalTheory_RankFibreKer_isFirstMax_eventually
-- name    : GlobalTheory.RankFibreKer.isFirstMax_eventually
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T19:13:45.037715+00:00
-- url     : https://prove2.me/theorems/3bf1ec33-f110-4bbb-a48e-b2513fef8d5c
-- title:
--   Rank Fibre Ker: is First Max eventually
-- statement:
--   The Rank Fibre Ker construction uses the is First Max eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMaximalMinorLocallyConstant.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMaximalMinorLocallyConstant.lean#L8-L39

import Mathlib
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmAOneApply
import Definitions.hex_9e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMaximalMinorLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SmGL GlobalTheory.WeilM GlobalTheory.RankFibre GlobalTheory.SplitWeil GlobalTheory.RankFibreKer
open GlobalTheory GlobalTheory.RankFibreKer

theorem GlobalTheory.RankFibreKer.isFirstMax_eventually (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a d : ℕ) (Y : Matrix (Fin a) (Fin d) k) (J : Fin a ↪ Fin d) :
    IsFirstMax Y J → ∀ᶠ Y' in nhds Y, IsFirstMax Y' J := by sorry
