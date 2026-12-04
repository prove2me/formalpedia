-- Prove2me | Theorems.hex_09.hex_6c.Thm_GlobalTheory_LinPair_Model_coinvQuot_point
-- name    : GlobalTheory.LinPair.Model.coinvQuot_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:14.292618+00:00
-- url     : https://prove2.me/theorems/096caf36-f291-552f-9a44-51baa3d758d5
-- title:
--   Model: coinv Quot point
-- statement:
--   The Model construction uses the coinv Quot point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCoinvQuotEmpty.lean#L82-L93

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

theorem GlobalTheory.LinPair.Model.coinvQuot_point (G G' H Y Y' : Type) [Group G] [Group G'] [Group H] [TopologicalSpace Y] [DiscreteTopology Y]
    [Finite Y] [Nonempty Y] [TopologicalSpace Y'] [Unique Y'] :
    IsCoinvQuot (1 : G × H →* Module.End ℂ (Y → ℂ)) (1 : G' × H →* Module.End ℂ (Y' → ℂ)) := by sorry
