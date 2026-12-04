-- Prove2me | Theorems.hex_1d.hex_55.Thm_gTLower_of
-- name    : gTLower_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:36.468391+00:00
-- url     : https://prove2.me/theorems/1d55c0d4-b317-5b46-829a-d70692bf1082
-- title:
--   g TLower of: g TLower of
-- statement:
--   The g TLower of construction uses the g TLower of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/GTLower.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/GTLower.lean#L7-L8

import Definitions.hex_1a.hex_c8.Def_Formalism_PeriodIntegrals_GTLower
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_b7.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTBranch
import Definitions.hex_72.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurFock
import Definitions.hex_2d.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_GTLowerOf
import Definitions.hex_7a.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTLower
import Theorems.hex_75.hex_5a.Thm_PI_WGL_gTLower_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem gTLower_of (h2 : Formalism.BasicNotions.FactDelDualNabla) : PI.GTLower := by sorry
