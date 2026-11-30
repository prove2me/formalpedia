-- Prove2me | Theorems.hex_1a.hex_fc.Thm_PI_SSE_sigmaStarEx
-- name    : PI.SSE.sigmaStarEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:20:30.79299+00:00
-- url     : https://prove2.me/theorems/1afcb73d-af93-50e0-8d20-f96a30a53cb6
-- title:
--   SSE: sigma Star Ex
-- statement:
--   The SSE construction uses the sigma Star Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/SigmaStarEx.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/SigmaStarEx.lean#L12-L13

import Mathlib
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaA
import Definitions.hex_00.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaNz
import Definitions.hex_ed.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Reduce
import Definitions.hex_5d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_GenEqOf
import Definitions.hex_ee.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_LatExt
import Definitions.hex_7e.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_SigmaStarEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SSE

theorem PI.SSE.sigmaStarEx : PI.SigmaStarEx := by sorry
