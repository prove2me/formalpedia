-- Prove2me | Theorems.hex_2e.hex_0a.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_one
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:05.61826+00:00
-- url     : https://prove2.me/theorems/2e0ab392-c7f2-544f-958a-e57cb8c75a58
-- title:
--   First Unit Series Integrality: double multiplication one
-- statement:
--   The First Unit Series Integrality construction uses the double multiplication one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L149-L153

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_one (G : FGLaw C dd) : mm2 G 1 = pt C (n := 2) dd 0 := by sorry
