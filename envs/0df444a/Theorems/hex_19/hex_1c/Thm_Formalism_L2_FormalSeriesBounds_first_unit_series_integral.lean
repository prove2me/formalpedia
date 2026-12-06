-- Prove2me | Theorems.hex_19.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_first_unit_series_integral
-- name    : Formalism.L2.FormalSeriesBounds.first_unit_series_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:32:35.340998+00:00
-- url     : https://prove2.me/theorems/191cdc51-6483-4b11-a98d-66c7ee976ed1
-- title:
--   Formal Series Bounds: first unit series integral
-- statement:
--   The Formal Series Bounds construction uses the first unit series integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L314-L321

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open FirstUnitSeriesIntegrality

theorem Formalism.L2.FormalSeriesBounds.first_unit_series_integral : FirstUnitSeriesIntegral := by sorry
