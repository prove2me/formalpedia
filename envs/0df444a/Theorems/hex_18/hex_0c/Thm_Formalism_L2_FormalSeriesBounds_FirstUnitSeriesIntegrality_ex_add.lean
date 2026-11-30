-- Prove2me | Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:29:03.150531+00:00
-- url     : https://prove2.me/theorems/180c2fa1-559e-44d3-84d6-f42a00071667
-- title:
--   First Unit Series Integrality: ex add
-- statement:
--   The First Unit Series Integrality construction uses the ex add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L47-L55

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_add {σ : Type} (f g : MvPowerSeries σ C) (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) : ex (f + g) = ex f * ex g := by sorry
