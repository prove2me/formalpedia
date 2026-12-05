-- Prove2me | Theorems.hex_03.hex_54.Thm_PI_UnitaryGroupMassFormula_UJClassMass_unitary_class_mass
-- name    : PI.UnitaryGroupMassFormula.UJClassMass.unitary_class_mass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:47:48.107869+00:00
-- url     : https://prove2.me/theorems/03544dd5-06ff-5a79-93aa-08cd08bc0625
-- title:
--   UJClass Mass: unitary class mass
-- statement:
--   The UJClass Mass construction uses the unitary class mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/UnitaryClassMass.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/UnitaryClassMass.lean#L18-L19

import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermCL
import Definitions.hex_2a.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermXB
import Definitions.hex_7c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LocalIntegralOfSubstitution
import Definitions.hex_08.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_TcoordBound
import Definitions.hex_d7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermC
import Definitions.hex_0d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LatticesCloseLocally
import Definitions.hex_18.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UnitaryClassMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass

theorem PI.UnitaryGroupMassFormula.UJClassMass.unitary_class_mass : PI.UJClassMass2.UJClassMass := by sorry
