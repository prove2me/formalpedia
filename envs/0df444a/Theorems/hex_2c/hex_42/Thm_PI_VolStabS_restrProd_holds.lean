-- Prove2me | Theorems.hex_2c.hex_42.Thm_PI_VolStabS_restrProd_holds
-- name    : PI.VolStabS.restrProd_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:08:43.780706+00:00
-- url     : https://prove2.me/theorems/2c422717-c94d-42ce-ba99-9afbb3316f51
-- title:
--   Vol Stab S: restr Prod holds
-- statement:
--   The Vol Stab S construction uses the restr Prod holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/RestrProdAlt.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/RestrProdAlt.lean#L11-L13

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_10.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdA
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdG
import Definitions.hex_96.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FiniteOnCompacts
import Definitions.hex_84.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RPGlue
import Definitions.hex_d2.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
import Definitions.hex_fc.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS

theorem PI.VolStabS.restrProd_holds : RestrProd := by sorry
