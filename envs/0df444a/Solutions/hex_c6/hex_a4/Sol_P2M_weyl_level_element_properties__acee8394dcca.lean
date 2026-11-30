-- Prove2me | solution 1 for P2M_weyl_level_element_properties__acee8394dcca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:22:23.828343+00:00
-- url     : https://prove2.me/submissions/23673634-f315-463d-83f5-10d4656ec563

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylConjugationFixedColumn_ReflectionScalarDualIsotropic
import Definitions.hex_09.hex_5c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylLevelElementProperties
import Theorems.hex_75.hex_bb.Thm_PI_IsotropicReflections_isotropic_reflection_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.WeylLevelElementFacts :=
  PI.IsotropicReflections.isotropic_reflection_properties
