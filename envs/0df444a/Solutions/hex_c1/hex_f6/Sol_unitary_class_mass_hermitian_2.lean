-- Prove2me | solution 2 for unitary_class_mass_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:56:16.127005+00:00
-- url     : https://prove2.me/submissions/91850338-39f1-4242-905b-727d09d22543

import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_18.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UnitaryClassMass
import Definitions.hex_b1.hex_6a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryClassMassHermitian
import Theorems.hex_03.hex_54.Thm_PI_UnitaryGroupMassFormula_UJClassMass_unitary_class_mass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UJClassMass2.UJClassMass :=
  PI.UnitaryGroupMassFormula.UJClassMass.unitary_class_mass
