-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.positivity_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:05:18.002403+00:00
-- url     : https://prove2.me/submissions/e66845ea-943e-43bd-9a26-3ab87346f21b

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Theorems.hex_1e.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBASM_posB_of
import Theorems.hex_0a.hex_ed.Thm_Formalism_FourierDecayAlt_P_module_form_pos_compact_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : P5.ThmPActualCpt → PBASM.PosB := fun hA => PBASM.posB_of hA module_form_pos_compact_support
end Formalism.FourierDecayAlt.P
