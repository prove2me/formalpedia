-- Prove2me | Theorems.hex_48.hex_0f.Thm_PI_VolStabS_exStab_of_orb
-- name    : PI.VolStabS.exStab_of_orb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:02:21.277247+00:00
-- url     : https://prove2.me/theorems/480f3d6a-d9db-556f-9bdc-8d2ce2e9f3d2
-- title:
--   Vol Stab S: ex Stab of orb
-- statement:
--   The Vol Stab S construction uses the ex Stab of orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExStabFin.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExStabFin.lean#L9-L10

import Definitions.hex_23.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabU
import Definitions.hex_52.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoClose
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu
import Definitions.hex_36.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS

theorem PI.VolStabS.exStab_of_orb (hO : OrbTup) (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab := by sorry
