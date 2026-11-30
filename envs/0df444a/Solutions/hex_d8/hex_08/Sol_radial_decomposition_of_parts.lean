-- Prove2me | solution 1 for radial_decomposition_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:09:26.173254+00:00
-- url     : https://prove2.me/submissions/ce515332-05e7-4f24-b92d-674225d68072

import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_cb.hex_1d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RadialDecompositionOfParts
import Theorems.hex_56.hex_e9.Thm_P2M_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_radial_decomposition_of_parts__2101ea3571b6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.RadialDecompositionOfParts := Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.radial_decomposition_of_parts'
