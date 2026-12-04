-- Prove2me | Theorems.hex_3a.hex_99.Thm_GlobalTheory_LinPair_Model_not_coinvQuot_two
-- name    : GlobalTheory.LinPair.Model.not_coinvQuot_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:24.993887+00:00
-- url     : https://prove2.me/theorems/3a994a91-338d-5c70-a57f-b76246370c0d
-- title:
--   Model: not coinv Quot two
-- statement:
--   The Model construction uses the not coinv Quot two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L95-L104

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

theorem GlobalTheory.LinPair.Model.not_coinvQuot_two {G Y : Type} [Group G] [TopologicalSpace Y] (om : G × Unit →* Module.End ℂ (Y → ℂ)) :
    ¬ IsCoinvQuot om (1 : Unit × Unit →* Module.End ℂ (Bool → ℂ)) := by sorry
