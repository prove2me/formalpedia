-- Prove2me | Theorems.hex_3b.hex_13.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_integral
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:13:28.164967+00:00
-- url     : https://prove2.me/theorems/3b1345cd-cd01-5a5e-aa6f-550b9d548857
-- title:
--   First Unit Series Integrality: first partial unit integral
-- statement:
--   The First Unit Series Integrality construction uses the first partial unit integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L289-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L289-L294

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_integral (Y : FBChart C V O dd) (n : ℕ) : IntS V (p1 Y n) := by sorry
