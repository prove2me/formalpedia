-- Prove2me | Theorems.hex_3d.hex_d7.Thm_PI_VolStabSW_restrProd_holds
-- name    : PI.VolStabSW.restrProd_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:03:23.721308+00:00
-- url     : https://prove2.me/theorems/3dd71ec9-8d67-4231-84b8-f470fdd648b1
-- title:
--   Vol Stab SW: restr Prod holds
-- statement:
--   The Vol Stab SW construction uses the restr Prod holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RestrProdAlt.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RestrProdAlt.lean#L11-L13

import Mathlib
import Definitions.hex_76.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdSt
import Definitions.hex_14.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdA
import Definitions.hex_48.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdG
import Definitions.hex_7e.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FiniteOnCompacts
import Definitions.hex_bd.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RPGlue
import Definitions.hex_a0.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RpAbsHolds
import Definitions.hex_8c.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProdAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW

theorem PI.VolStabSW.restrProd_holds : RestrProd := by sorry
