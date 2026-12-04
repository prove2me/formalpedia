-- Prove2me | Theorems.hex_43.hex_56.Thm_GlobalTheory_LinPair_Model_not_coinvQuot_sign
-- name    : GlobalTheory.LinPair.Model.not_coinvQuot_sign
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:32.30774+00:00
-- url     : https://prove2.me/theorems/4356c13b-ff02-52f3-8875-3f9c362c0738
-- title:
--   Model: not coinv Quot sign
-- statement:
--   The Model construction uses the not coinv Quot sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L115-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L115-L126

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

theorem GlobalTheory.LinPair.Model.not_coinvQuot_sign (om : Unit × ℂˣ →* Module.End ℂ (Unit → ℂ)) (hom : ∀ u φ, om (1, u) φ = (u : ℂ) • φ) :
    ¬ IsCoinvQuot om (1 : Unit × ℂˣ →* Module.End ℂ (Unit → ℂ)) := by sorry
