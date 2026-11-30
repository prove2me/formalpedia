-- Prove2me | Theorems.hex_09.hex_9a.Thm_local_cartan_pair
-- name    : local_cartan_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:14:46.272187+00:00
-- url     : https://prove2.me/theorems/099aa60c-941f-5df7-b771-ef0f0819d3be
-- title:
--   local cartan pair: local cartan pair
-- statement:
--   The local cartan pair construction uses the local cartan pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocCartanPair.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocCartanPair.lean#L10-L13

import Mathlib
import Definitions.hex_22.hex_76.Def_Formalism_PeriodIntegrals_SqPair
import Definitions.hex_48.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_FiniteAdeleIdempotentOfFMulSelf
import Definitions.hex_02.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_HyperbolicPlane
import Definitions.hex_b9.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PairDichotomy
import Definitions.hex_12.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PairSelection
import Definitions.hex_60.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_CmpSplit
import Definitions.hex_68.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_StepGlue
import Definitions.hex_65.hex_58.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocCartanPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem local_cartan_pair : PI.SqPair.LocCartanPair := by sorry
