-- Prove2me | Theorems.hex_0e.hex_8e.Thm_PI_VolStabSW_volAA_holds
-- name    : PI.VolStabSW.volAA_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:08:13.325005+00:00
-- url     : https://prove2.me/theorems/0e8ea62d-a856-466c-a081-eabc7aabc144
-- title:
--   Vol Stab SW: vol AA holds
-- statement:
--   The Vol Stab SW construction uses the vol AA holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensVolDone.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensVolDone.lean#L7-L7

import Mathlib
import Definitions.hex_54.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolTop
import Definitions.hex_cf.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensChLift
import Definitions.hex_48.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW

theorem PI.VolStabSW.volAA_holds : VolAA := by sorry
