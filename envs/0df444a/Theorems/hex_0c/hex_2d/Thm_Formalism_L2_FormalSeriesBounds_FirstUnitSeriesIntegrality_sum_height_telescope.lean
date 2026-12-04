-- Prove2me | Theorems.hex_0c.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_sum_height_telescope
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.sum_height_telescope
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:32.47969+00:00
-- url     : https://prove2.me/theorems/0c2d6180-54de-5063-a246-75268e2fab22
-- title:
--   First Unit Series Integrality: sum height telescope
-- statement:
--   The First Unit Series Integrality construction uses the sum height telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L253-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L253-L262

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.sum_height_telescope (Y : FBChart C V O dd) (L : ℕ) (hL : 1 ≤ L) :
    ∑ i ∈ Finset.range (L - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1)) = Y.h - gg Y L + (L - 1) • Y.h := by sorry
