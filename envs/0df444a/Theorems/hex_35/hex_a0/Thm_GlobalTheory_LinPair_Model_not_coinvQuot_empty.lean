-- Prove2me | Theorems.hex_35.hex_a0.Thm_GlobalTheory_LinPair_Model_not_coinvQuot_empty
-- name    : GlobalTheory.LinPair.Model.not_coinvQuot_empty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:33.3826+00:00
-- url     : https://prove2.me/theorems/35a084a9-e036-5cfa-8877-443b9e890303
-- title:
--   Model: not coinv Quot empty
-- statement:
--   The Model construction uses the not coinv Quot empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L106-L113

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model

theorem GlobalTheory.LinPair.Model.not_coinvQuot_empty {G G' H Y' : Type} [Group G] [Group G'] [Group H] [TopologicalSpace Y']
    (om : G × H →* Module.End ℂ (Empty → ℂ)) (om' : G' × H →* Module.End ℂ (Y' → ℂ)) (hle : locAug om' ≤ SB Y') :
    ¬ IsCoinvQuot om om' := by sorry
