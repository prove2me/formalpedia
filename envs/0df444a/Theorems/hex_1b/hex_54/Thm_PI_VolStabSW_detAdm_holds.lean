-- Prove2me | Theorems.hex_1b.hex_54.Thm_PI_VolStabSW_detAdm_holds
-- name    : PI.VolStabSW.detAdm_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:36:52.557823+00:00
-- url     : https://prove2.me/theorems/1b54a7cb-8b25-4bf1-a655-fad8e81db778
-- title:
--   Vol Stab SW: det Adm holds
-- statement:
--   The Vol Stab SW construction uses the det Adm holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DetAdm.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DetAdm.lean#L106-L109

import Mathlib
import Definitions.hex_09.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmC
import Definitions.hex_a4.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuInvSt
import Definitions.hex_7e.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW

theorem PI.VolStabSW.detAdm_holds : DetAdm := by sorry
