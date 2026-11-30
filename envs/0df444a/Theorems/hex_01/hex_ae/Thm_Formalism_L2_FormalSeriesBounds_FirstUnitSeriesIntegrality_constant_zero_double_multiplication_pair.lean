-- Prove2me | Theorems.hex_01.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_double_multiplication_pair
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.constant_zero_double_multiplication_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:34:04.603905+00:00
-- url     : https://prove2.me/theorems/01ae582c-725e-4987-8b54-28d92405cb3d
-- title:
--   First Unit Series Integrality: constant zero double multiplication pair
-- statement:
--   The First Unit Series Integrality construction uses the constant zero double multiplication pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L181-L185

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.constant_zero_double_multiplication_pair (Y : FBChart C V O dd) (n : ℕ) :
    Z0 (![mm2 Y.B.G n, pt C (n := 2) dd 1] : Fin 2 → Pt C 2 dd) := by sorry
